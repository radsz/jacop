/*
 * Solve.java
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

import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.lang.management.ManagementFactory;
import java.lang.management.MemoryPoolMXBean;
import java.lang.management.MemoryUsage;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.text.NumberFormat;
import java.time.Duration;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.Consumer;
import java.util.function.DoubleUnaryOperator;
import java.util.function.IntFunction;
import java.util.function.LongSupplier;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.SolutionHint;
import org.jacop.api.VarMap;
import org.jacop.constraints.AbstractElement;
import org.jacop.constraints.BoolClause;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Routes;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.SumWeight;
import org.jacop.constraints.TableCliques;
import org.jacop.constraints.XexpYeqZ;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XmulYeqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.binpacking.Binpacking;
import org.jacop.constraints.cfn.CostNetworkBound;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.diffn.Nooverlap;
import org.jacop.constraints.lp.FeasibilityPump;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.lp.TimeIndexedBound;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.RucopTrace;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;
import org.jacop.floats.constraints.FloatNewton;
import org.jacop.floats.constraints.LinearFloatRelaxation;
import org.jacop.floats.constraints.PplusQeqR;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.floats.search.FloatCid;
import org.jacop.floats.search.FloatDive;
import org.jacop.floats.search.LargestDomainFloat;
import org.jacop.floats.search.SplitSelectFloat;
import org.jacop.fz.constraints.ClampedBounds;
import org.jacop.fz.constraints.ClausalCompiler;
import org.jacop.fz.constraints.ClausalModel;
import org.jacop.fz.constraints.CostNetworkDetector;
import org.jacop.fz.constraints.ObjectiveDetector;
import org.jacop.fz.constraints.ObjectiveScaling;
import org.jacop.fz.constraints.Support;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.jasat.lcg.CoreSearch;
import org.jacop.jasat.lcg.LcgSolver;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.ShiftExplanation;
import org.jacop.presolve.AtMostOneRule;
import org.jacop.presolve.AtMostOnes;
import org.jacop.presolve.BooleanProducts;
import org.jacop.presolve.CumulativeReductions;
import org.jacop.presolve.Derivation;
import org.jacop.presolve.DominanceNogoods;
import org.jacop.presolve.Entry;
import org.jacop.presolve.ImpliedConstraints;
import org.jacop.presolve.ObjectivePresolve;
import org.jacop.presolve.Presolver;
import org.jacop.presolve.Probing;
import org.jacop.presolve.ProbingRule;
import org.jacop.presolve.Rule;
import org.jacop.presolve.Tabling;
import org.jacop.satwrapper.SatTranslation;
import org.jacop.search.AfcMax;
import org.jacop.search.AfcMaxDeg;
import org.jacop.search.ComparatorVariable;
import org.jacop.search.ConsistencyListener;
import org.jacop.search.CreditCalculator;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.ExitListener;
import org.jacop.search.FailConstraintsStatistics;
import org.jacop.search.ImpactsBase;
import org.jacop.search.Indomain;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMiddle;
import org.jacop.search.IndomainMin;
import org.jacop.search.InitializeListener;
import org.jacop.search.LastConflictSelect;
import org.jacop.search.Lds;
import org.jacop.search.LpGuidedSelect;
import org.jacop.search.PrioritySearch;
import org.jacop.search.RectanglePlacementSelect;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SequenceSelect;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SimpleSolutionListener;
import org.jacop.search.SmallestMax;
import org.jacop.search.SmallestMin;
import org.jacop.search.SplitSelect;
import org.jacop.search.WeightedDegree;
import org.jacop.search.free.DomWdeg;
import org.jacop.search.free.FrbaDom;
import org.jacop.search.free.FreeSearch;
import org.jacop.search.free.IndomainBoundImpact;
import org.jacop.search.free.IndomainLastSolution;
import org.jacop.search.free.LastConflict;
import org.jacop.search.free.PickDom;
import org.jacop.search.free.RestartNoGoods;
import org.jacop.search.free.RoundRobinSelect;
import org.jacop.search.free.SearchMonitor;
import org.jacop.search.lns.AdaptiveLns;
import org.jacop.search.ls.BinCompletion;
import org.jacop.search.ls.FunctionalTabuSearch;
import org.jacop.search.ls.LocalSearch;
import org.jacop.search.ls.MaxSatLocalSearch;
import org.jacop.search.ls.ProjectSchedule;
import org.jacop.search.ls.ScheduleResources;
import org.jacop.search.restart.Calculator;
import org.jacop.search.restart.ConstantCalculator;
import org.jacop.search.restart.GeometricCalculator;
import org.jacop.search.restart.LinearCalculator;
import org.jacop.search.restart.LubyCalculator;
import org.jacop.search.restart.ProbeCalculator;
import org.jacop.search.restart.RestartHook;
import org.jacop.search.restart.RestartSearch;
import org.jacop.set.constraints.SetMirror;
import org.jacop.set.core.SetVar;
import org.jacop.set.search.IndomainSetMin;

/**
 * The parser part responsible for parsing the solve part of the flatzinc file, building a related
 * search and executing it.
 *
 * <p>Current implementation runs also final search on all variables to ensure that they are ground.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
public class Solve<T extends Var> implements ParserTreeConstants {

  static final String P = System.getProperty("fz_system_timer");
  // the store searched: the loaded store, or the store derived from it by presolve
  Store store;
  final boolean debug = false;
  final boolean printSearchInfo = false;
  final SatTranslation sat;
  final NumberFormat nf = NumberFormat.getInstance(Locale.of("en"));
  // the best solution found without -a, printed when the run ends; volatile, since the shutdown
  // hook and the watchdog print it from their own threads while the search goes on
  public volatile StringBuffer lastSolution;

  // held while the answer of the run is printed, by the search or by the shutdown hook (SIGTERM),
  // which runs while the search goes on: whichever comes first prints the answer
  private final Object answerLock = new Object();
  private boolean answered;

  // the model's integer variables by name, whose values a portfolio thread shares with the others
  private String[] sharedNames;
  private IntVar[] sharedVars;
  // the variables search uses, in the searched store
  Tables dictionary;
  // the variables output prints, in the loaded store
  Tables output;
  // the derivation of the searched store, or null when the loaded store is searched
  Derivation presolve;
  // the variables that no constraint touched before presolve, in the searched store (presolve
  // maps them), and whether a variable of the default search, or one that is not output, was
  // touched then: what the search labels last does not depend on what presolve removed
  private Set<Var> untouchedBeforePresolve = Set.of();
  private boolean touchedBeforePresolve;
  private boolean touchedHiddenBeforePresolve;
  // the symmetry breaking that ran, or null: its constraints, which the model does not imply, may
  // differ between portfolio threads, so learnt clauses go only to threads that posted the same
  private SymmetryBreaking symmetry;
  // the variables of the CNF that the store leaves free, taken before the first reduction that
  // keeps only some solutions (clausalDropped), or null
  private Set<Var> clausalDropped;
  // the variables covering dominance fixed to 0: like symmetry breaking it keeps only some optima,
  // so a thread whose symmetry search ran out of time and posted nothing does not share clauses
  // learnt under it with threads that posted lex-leader constraints
  private int coveringFixed;
  Options options;
  int initNumberConstraints;
  Timer timer;
  long startCpu;
  long initTime;
  long searchTime;
  SelectChoicePoint<T> variableSelection;
  ArrayList<Search<T>> listSeqSearches;
  boolean heuristicSeqSearch;
  Var costVariable;
  // the best solution and bound of the optimisation, for --gap and the objectiveBound statistic
  private ObjectiveGap objectiveGap;
  // the variable of the solve item; for maximisation costVariable is its negation
  Var objectiveVariable;
  // restart search
  Calculator restartCalculator;
  RestartSearch<T> rs;
  // free search with the FreeSearch engine
  FreeSearch freeSearch;
  FreeSearch.Status freeSearchStatus;
  LcgSolver lcg;
  // -a and -n N of a satisfaction model whose search annotation decides a variable that is not
  // printed: the outputs printed before, so that each is printed once (null otherwise)
  private DistinctOutputs<T> distinctOutputs;
  // the untouched outputs that the search of the outputs labels last, below the completion
  private Set<Var> untouchedLast = Set.of();
  // whether the engine that prints tells the solutions apart by the output itself (LCG blocking
  // the printed values, free search distinct on the outputs), so that no key is kept
  private boolean printsDistinct;
  // the solver of a model of clauses alone, which JaSAT solves without lazy clause generation
  private CdclSolver pureSat;
  // set when pureSat solved the CNF of a model compiled by ClausalCompiler
  private boolean clausalSolved;

  // a variable of the pure clause model fixed by its complement symmetry
  private boolean pureComplementFixed;

  // the linear constraints and the lex-leader pairs the pure clause model took as clauses
  private int pureShaped;

  private int pureLexPairs;

  private int pureCardinalities;
  int lcgStatus;

  // the linear relaxation (--lp), or null
  private LinearRelaxation linearRelaxation;
  // the relaxation that tries to refute a satisfaction model at the root
  // (LinearRelaxation.refutation)
  private LinearRelaxation refutation;
  private long refutationBuildNanos;

  // above this many default search variables, the default search under --lcg branches in input
  // order instead of dom/wdeg, whose scan over all of them at every decision costs too much
  private static final int DOM_WDEG_LIMIT =
      Integer.getInteger("org.jacop.fz.lcgDomWdegLimit", 50_000);

  // free search without a search annotation branches on the variables that no defines_var
  // annotation names before the defined ones (see definedLast): "first" (default) until the first
  // solution under LCG and always without learning, "always" also after it under LCG, "false"
  // all in one order
  static final boolean DEFINED_LAST =
      !"false".equals(System.getProperty("org.jacop.fz.definedLast"));

  // with org.jacop.fz.definedLast=always the LCG default search keeps the defined variables out
  // also after the first solution
  static final boolean DEFINED_LAST_ALWAYS =
      "always".equals(System.getProperty("org.jacop.fz.definedLast"));

  // fixed search's activity runs follow the relaxation's root solution, not its last one, which
  // comes from another branch
  private static final boolean LP_GUIDE_ROOT =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.lpGuideRoot", Boolean.TRUE.toString()));

  // under -f the root solution of a relaxation large by its rows guides the search only when it has
  // at least this many columns (-Dorg.jacop.lp.largeGuideColumns)

  // whether the search follows the relaxation's solution by default (lcg-lp-branching auto)
  private boolean lpGuidedByDefault(LinearRelaxation r, boolean free) {
    if (r.simplexValueColumns() > 0) {
      return true;
    }
    if (!free) {
      return false;
    }
    return r.treeConstraints() > 0
        || r.objective() != null && (r.setRows() || dictionary.overlapSetRows(r.objective()))
        || r.largeByRows() && r.columns() >= LARGE_GUIDE_COLUMNS;
  }

  private static final int LARGE_GUIDE_COLUMNS =
      Integer.getInteger("org.jacop.lp.largeGuideColumns", 10_000);

  // the clique rows of binary tables in the linear relaxation (-Dorg.jacop.lp.tableCliques=false
  // turns them off)
  // the time-indexed bound of the cumulative resources (TimeIndexedBound), off by default
  private static final boolean TIME_INDEXED = Boolean.getBoolean("org.jacop.lp.timeIndexed");
  // a float objective searched by bisection of its range (executeFloatBisection), not by asking
  // each solution to improve by the next float below the last one
  private static final boolean FLOAT_BISECTION =
      !"false".equals(System.getProperty("org.jacop.fz.floatBisection"));

  // the LP relaxation of the linear float rows of a float objective (LinearFloatRelaxation)
  private static final boolean FLOAT_LP =
      !"false".equals(System.getProperty("org.jacop.fz.floatLp"));

  private static final int FLOAT_LP_ROWS = Integer.getInteger("org.jacop.fz.floatLpRows", 5000);

  private LinearFloatRelaxation floatRelaxation;
  // whether no declared float variable was fixed when the rows of floatRelaxation were read
  private boolean floatRowsOfModel;

  // the bisection of a float objective first tries the point of the relaxation (pointProbe)
  private static final boolean FLOAT_LP_POINT =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.floatLpPoint", "true"));

  // the solutions of a float objective's branch and bound before it turns to bisection
  // the node budget of a run of the bisection, at least the nodes so far
  private static final long STEP_NODES = Long.getLong("org.jacop.fz.floatStepNodes", 100_000);

  // the node budget of the branch and bound that checks a float optimum within the precision
  private static final long VERIFY_NODES = Long.getLong("org.jacop.fz.floatVerifyNodes", 5_000);

  // the node budget of the completion that splits the floats left out by the search below one
  // node of it: a box it does not decide within the budget is not reported, and the run no longer
  // claims optimality or unsatisfiability (m2759: a cost bound infeasible by less than the
  // precision made one check enumerate precision-size boxes for ever)
  private static final long FLOAT_CHECK_NODES =
      Long.getLong("org.jacop.fz.floatCheckNodes", 10_000);

  // free search splits the float variables of the model before the ones MiniZinc introduced
  private static final boolean FLOAT_DECISION_FIRST =
      !"false".equals(System.getProperty("org.jacop.fz.floatDecisionFirst"));

  private static final int FLOAT_CRAWL = Integer.getInteger("org.jacop.fz.floatCrawl", 1000);

  // how far above lo, relative to max(1, |best|), a float cost steps down by max(1, |best|) in
  // place of bisecting
  private static final double FAR = 1e6;

  private TimeIndexedBound timeIndexedBound;

  private static final boolean TABLE_CLIQUES =
      !"false".equals(System.getProperty("org.jacop.lp.tableCliques"));
  // the cost of the last solution LCG printed; the shutdown hook may print the statistics while
  // LcgSolver is between two runs and holds no solution
  int lcgLastCost;
  // the cost of the best solution printed by any search, Integer.MAX_VALUE before the first one;
  // a later search that starts afresh (the local search and free search after LCG gave way) must
  // beat it
  private final AtomicInteger bestPrintedCost = new AtomicInteger(Integer.MAX_VALUE);
  // the search annotation of the model, interleaved with free search
  SearchItem<T> annotatedSearch;
  // -------- for print-out of statistics
  boolean singleSearch;
  boolean result;
  boolean optimization;
  boolean minimize;
  SearchItem<T> si;
  // single search
  boolean defaultSearch;
  DepthFirstSearch<T> label;
  // --------
  DepthFirstSearch<T>[] finalSearch;
  // labels the variables a search on output variables leaves out
  DepthFirstSearch<T> completionSearch;
  // labels the integer and Boolean variables it leaves out, after completionSearch labelled the
  // set variables
  DepthFirstSearch<T> completionChild;
  // splits the float variables it leaves out, below completionSearch or in its place
  DepthFirstSearch<T> floatCompletion;
  // the computed hidden floats that the completion search splits first, while they are wide
  private FloatVar[] computedFloats = new FloatVar[0];
  // a float completion gave up a box within its node budget (FLOAT_CHECK_NODES), so the search
  // did not explore everything
  private boolean floatCheckGaveUp;
  // org.jacop.fz.splitComputedFloats: how the completion search treats the float variables
  // MiniZinc introduced. "false" leaves them all to propagation; "leaf" (the default, or "true")
  // splits the computed ones while they are wider than the precision and then those without a
  // definition as the others; "solution" splits the computed ones only at each box the
  // completion is about to accept, by a find-one search whose box then narrows it
  private final String splitComputedFloats = splitComputedFloatsMode();
  // Values for search created from flatzinc
  DepthFirstSearch<T> flatzincDfs;
  SelectChoicePoint<T> flatzincVariableSelection;
  Var flatzincCost;
  int solveKind = -1;
  FailConstraintsStatistics failStatistics;
  int numberSolutions;
  // set with the first solution, for the check of LCG's speed on its own thread
  private volatile boolean solutionFound;
  // relax and reconstruct
  IntVar[] relaxVars;
  int probability;
  int finalNumberSolutions;

  // Search type literals
  private static final String INT_SEARCH = "int_search";
  private static final String SET_SEARCH = "set_search";
  private static final String BOOL_SEARCH = "bool_search";
  private static final String FLOAT_SEARCH = "float_search";
  private static final String SEQ_SEARCH = "seq_search";
  private static final String PRIORITY_SEARCH = "priority_search";
  private static final String WARM_START = "warm_start";
  private static final String COMPLETE = "complete";
  // Solve kind literals
  private static final String SATISFY = "satisfy";
  private static final String MINIMIZE_LITERAL = "minimize";
  private static final String MAXIMIZE_LITERAL = "maximize";
  // Output message literals
  private static final String SEPARATOR_LINE = "==========";
  private static final String TIME_OUT_MSG = "%% =====TIME-OUT=====";
  private static final String MZN_STAT_OBJECTIVE = "%%%mzn-stat: objective=";

  /**
   * It creates a parser for the solve part of the flatzinc file.
   *
   * @param store the constraint store within which context the search will take place.
   * @param sat sat translation used
   */
  public Solve(Store store, SatTranslation sat) {
    this.store = store;
    this.sat = sat;
    this.nf.setGroupingUsed(false);
  }

  /**
   * Rejects a model whose objective names no variable or parameter of the model. Minimizing such an
   * objective was solved as satisfaction, -a then printed every solution and -p no completion, and
   * maximizing it failed with a NullPointerException.
   *
   * @param astTree the root of the parsed model.
   * @param table the variables and parameters of the model.
   * @throws IllegalArgumentException when the objective is an unknown identifier.
   */
  public static void checkObjective(SimpleNode astTree, Tables table) {
    for (int i = 0; i < astTree.jjtGetNumChildren(); i++) {
      SimpleNode node = (SimpleNode) astTree.jjtGetChild(i);
      if (node == null || node.getId() != JJTMODELEND) {
        continue;
      }
      SimpleNode item = (SimpleNode) node.jjtGetChild(0);
      SimpleNode kind = (SimpleNode) item.jjtGetChild(item.jjtGetNumChildren() - 1);
      if (kind.jjtGetNumChildren() > 0
          && kind.jjtGetChild(0) instanceof ASTSolveExpr expr
          && expr.getType() == 0) {
        String ident = expr.getIdent();
        if (table.getVariable(ident) == null
            && table.checkInt(ident) == null
            && table.getFloatVariable(ident) == null
            && table.checkFloat(ident) == null) {
          throw new IllegalArgumentException(
              "Symbol \""
                  + ident
                  + "\" does not have assigned value when refered; execution aborted");
        }
      }
    }
  }

  /**
   * Solves the flatzinc model represented by the AST tree.
   *
   * @param astTree the abstract syntax tree of the model
   * @param table the tables containing all variable definitions
   * @param opt the options for solving
   */
  public void solveModel(SimpleNode astTree, Tables table, Options opt) {
    modelRoot = astTree;

    dictionary = table;

    // use restart search if defined by options in command line;
    // default "none"
    switch (opt.getRestartType()) {
      case NONE:
        break;
      case CONSTANT:
        restartCalculator = new ConstantCalculator(opt.getRestartScale());
        break;
      case LINEAR:
        restartCalculator = new LinearCalculator(opt.getRestartScale());
        break;
      case LUBY:
        restartCalculator = new LubyCalculator(opt.getRestartScale());
        break;
      case GEOMETRIC:
        restartCalculator = new GeometricCalculator(opt.getRestartBase(), opt.getRestartScale());
        break;
      default:
        throw new RuntimeException("Internal error; wrong restart type");
    }

    if (dictionary.clausalModel != null) {
      clausalDropped = clausalDropped(dictionary.clausalModel);
    }

    int n = astTree.jjtGetNumChildren();

    for (int i = 0; i < n; i++) {
      SimpleNode node = (SimpleNode) astTree.jjtGetChild(i);

      if (node != null && node.getId() == JJTMODELEND) {
        ASTSolveItem solveItem = (ASTSolveItem) node.jjtGetChild(0);
        if (opt.symmetry()) {
          options = opt;
          untilTimeOut(() -> breakSymmetries(astTree, solveItem, opt));
        }
        search(solveItem, table, opt);
      }
    }
  }

  /**
   * Drops the parsed variable and constraint items of the model once the model is built and the
   * search is about to start: the store holds what was built from them, and only the solve item is
   * read from here on. The parser keeps the root of the parse tree on its stack for the whole
   * search, so without this the parse tree stays live: 29 % of the heap of nside EASY_200_50 and
   * most of the heap of the largest models.
   *
   * @param solveItem the solve item, whose branch of the parse tree is kept
   */
  private void releaseModelItems(SimpleNode solveItem) {
    if (modelRoot != null) {
      releaseAllBut(modelRoot, solveItem);
    }
  }

  // the root of the parse tree of the model being solved: its nodes do not keep their parent
  private SimpleNode modelRoot;

  /**
   * Cuts every branch of the parse tree but the one of a node: the children of its ancestors other
   * than the path to it, and the children of those, the variable and constraint items. The parser
   * keeps the root, so the items it held are then free, but for the nodes another structure keeps,
   * which reach their own children only (a node does not keep its parent).
   *
   * @param root the root of the parse tree
   * @param solveItem the node whose branch is kept
   */
  static void releaseAllBut(SimpleNode root, SimpleNode solveItem) {
    List<SimpleNode> path = pathTo(root, solveItem, 2);
    for (int k = path.size() - 2; k >= 0; k--) {
      SimpleNode parent = path.get(k);
      Node kept = path.get(k + 1);
      for (int i = 0; i < parent.jjtGetNumChildren(); i++) {
        Node child = parent.jjtGetChild(i);
        if (child != kept) {
          // and its own items, so that the item lists hold none of them
          if (child instanceof SimpleNode released) {
            released.releaseChildren();
          }
          parent.releaseChild(i);
        }
      }
    }
  }

  /**
   * The nodes from a node down to one of its descendants, both included, found within a depth, or
   * the empty list. The solve item is two levels below the root, under the model end.
   */
  private static List<SimpleNode> pathTo(SimpleNode from, SimpleNode to, int depth) {
    if (from == to) {
      List<SimpleNode> path = new ArrayList<>();
      path.add(to);
      return path;
    }
    if (depth > 0) {
      for (int i = 0; i < from.jjtGetNumChildren(); i++) {
        if (from.jjtGetChild(i) instanceof SimpleNode child) {
          List<SimpleNode> path = pathTo(child, to, depth - 1);
          if (!path.isEmpty()) {
            path.addFirst(from);
            return path;
          }
        }
      }
    }
    return List.of();
  }

  /**
   * Breaks the variable symmetries of the model with lex-leader constraints in the loaded store,
   * before presolve, if any, derives the store to search. Symmetry breaking loses solutions, so it
   * is not done when a satisfaction problem asks for more than one solution; it keeps the optimum,
   * since the objective variable is kept by every symmetry.
   */
  private void breakSymmetries(SimpleNode astTree, ASTSolveItem item, Options opt) {
    ASTSolveKind kind = (ASTSolveKind) item.jjtGetChild(item.jjtGetNumChildren() - 1);
    boolean satisfy = getKind(kind.getKind()) == 0;
    if (satisfy && (opt.getAll() || opt.getNumberSolutions() > 1)) {
      return;
    }
    // JaSAT solves the compiled CNF, which gets the clauses of the value precedences posted in the
    // store (XCSP 2026 ColoredGrid-09: UNSAT in 3 s with its value precedence, no answer in 600 s
    // without it); a model with a constraint the CNF does not take, by default those of variable
    // symmetries (Hadamard-27 26 s with lazy clause generation, no answer in 240 s from the CNF
    // with or without their clauses), goes to lazy clause generation with the constraints
    boolean clausal = dictionary.clausalModel != null;
    String clausalSymmetry = ClausalCompiler.symmetry();
    if (clausal && "off".equals(clausalSymmetry)) {
      return;
    }
    if (dictionary.onRestart != null) {
      // the restart constraints refer to earlier solutions
      return;
    }
    IntVar objective = null;
    if (!satisfy) {
      ASTSolveExpr e = (ASTSolveExpr) kind.jjtGetChild(0);
      if (e.getType() == 0) {
        if (dictionary.getFloatVariable(e.getIdent()) != null) {
          return;
        }
        objective = dictionary.getVariable(e.getIdent());
      } else if (e.getType() == 1) {
        IntVar[] a = dictionary.getVariableArray(e.getIdent());
        if (a == null) {
          if (dictionary.variableFloatArrayTable.containsKey(e.getIdent())) {
            return;
          }
        } else {
          objective = a[e.getIndex()];
        }
      } else {
        return;
      }
    }
    // free search: -f, or no search annotation (searchCountOne sets it for the search later)
    boolean free =
        opt.freeSearch()
            || item.jjtGetNumChildren() == 1
                && opt.freeSearchWithoutAnnotation()
                && !opt.complementarySearch();
    if (satisfy
        && opt.lcg()
        && free
        && opt.proof() == null
        && opt.portfolioWorker() == null
        && PureClauseModel.complementSymmetric(store, sat.collectedClauses())) {
      // clauses closed under complement go to JaSAT with one variable fixed instead
      if (opt.debug()) {
        FzConsole.println("% complement symmetric clauses: no lex-leader symmetry breaking");
      }
      return;
    }
    List<Var> order = new ArrayList<>();
    for (int i = 0; i < item.jjtGetNumChildren() - 1; i++) {
      annotationVariables((SimpleNode) item.jjtGetChild(i), order);
    }

    // the automorphism search takes at most a second (org.jacop.fz.symmetryTime, in milliseconds),
    // and at most a twentieth of the time left
    long budget = Long.getLong("org.jacop.fz.symmetryTime", 1000);
    if (opt.getRemainingTimeOut() > 0) {
      budget = Math.min(budget, opt.getRemainingTimeOut() / 20);
    }
    if (CdclSolver.VIRTUAL_CLOCK) {
      // under the virtual clock runs repeat exactly, so only the work bound ends the search: a
      // wall-time budget on a loaded machine dropped all 54 generators of oocsp_racks_030_mii8_cc
      // and made the nightly guard report 3.7 times the search work
      budget = 3_600_000L;
    }
    long start = timer.getCpuTime();
    // the symmetries are those of the parsed model, so they may move variables that a detector
    // left without constraints (the singletons of the set unions of gt-sort 2025)
    List<Var> unconstrained =
        dictionary.unusedVariables.stream().filter(v -> v.sizeConstraints() == 0).toList();
    symmetry = new SymmetryBreaking(store, dictionary);
    SymmetryBreaking.Outcome o =
        symmetry
            .clausal(
                "lcg".equals(clausalSymmetry) ? null : dictionary.clausalModel,
                "all".equals(clausalSymmetry),
                clausalDropped == null ? Set.of() : clausalDropped)
            .keepLargest(largestFirst(item))
            .branchesOnSets(branchesOnSets(item))
            .freeSearch(opt.freeSearch())
            .run(
                astTree,
                objective,
                !satisfy && getKind(kind.getKind()) == 1,
                order,
                budget * 1_000_000L);
    long time = timer.getCpuTime() - start;
    // a variable that symmetry breaking constrained is used: LCG must have literals for it (a set
    // without its mirror failed LcgSolver) and branch on it. It stays in unusedVariables: its value
    // in the store is not that of its definition in the parsed model, so the CNF must not be given
    // it and the objective presolve must not read the items over it
    for (Var v : unconstrained) {
      if (v.sizeConstraints() > 0) {
        dictionary.symmetryConstrained.add(v);
      }
    }
    if (clausal
        && (!symmetry.clausalComplete()
            || "lcg".equals(clausalSymmetry) && o.constraints() + o.precedences() > 0)) {
      dictionary.clausalModel = null;
      if (opt.debug()) {
        FzConsole.println("% clausal model left out: symmetry breaking it does not encode");
      }
    }
    if (!store.consistency()) {
      throw Store.failException;
    }
    if (opt.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: symmetryTime="
              + time / 1_000_000_000.0
              + "\n%%%mzn-stat: symmetryGraphVertices="
              + o.vertices()
              + "\n%%%mzn-stat: symmetryGenerators="
              + o.generators()
              + "\n%%%mzn-stat: symmetryConstraints="
              + o.constraints()
              + "\n%%%mzn-stat: symmetryValuePrecedences="
              + o.precedences()
              + "\n%%%mzn-stat: symmetryOrbitopes="
              + o.orbitopes()
              + "\n%%%mzn-stat: symmetrySchreierSimsCuts="
              + o.cuts()
              + "\n%%%mzn-stat: symmetrySchreierSimsImplied="
              + o.impliedCuts()
              + "\n%%%mzn-stat: symmetryValueSwaps="
              + symmetry.swaps()
              + "\n%%%mzn-stat: symmetrySearchComplete="
              + o.complete()
              + (o.skipped() != null ? "\n%% symmetry: model not handled, " + o.skipped() : "")
              + "\n%%%mzn-stat-end");
    }
  }

  // the dominance nogoods are on by default for fixed search: on the 39 instances where they fire
  // (trucking, spot5, shortest_path, pattern-set-mining, unit-commitment, table-layout,
  // maximum-dag, aircraft-disassembly) at 600 s they prove 26 instead of 24 and improve 10
  // objectives, 1 worse; under -f they are neutral (3 better, 4 worse, 31 = 31 proved), so they
  // stay off there. A proof does not log them. org.jacop.fz.dominance=true or false overrides
  private boolean dominanceOn() {
    String p = System.getProperty("org.jacop.fz.dominance");
    if (p != null) {
      return Boolean.parseBoolean(p);
    }
    return !options.freeSearch() && options.proof() == null;
  }

  /**
   * Imposes the automatic dominance breaking nogoods of {@link DominanceNogoods} (Lee and Zhong,
   * IJCAI 2020; CP 2022) for an integer objective. They keep every optimum but drop solutions that
   * are not optimal, so they are not used for satisfaction problems or with restart constraints.
   */
  private void dominanceNogoods(ASTSolveItem node) {
    if (dictionary.onRestart != null
        || !(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr)) {
      return;
    }
    IntVar objective =
        switch (expr.getType()) {
          case 0 -> dictionary.getVariable(expr.getIdent());
          case 1 -> {
            IntVar[] a = dictionary.getVariableArray(expr.getIdent());
            yield a == null ? null : a[expr.getIndex()];
          }
          default -> null;
        };
    if (objective == null) {
      return;
    }
    long start = timer.getCpuTime();
    DominanceNogoods dominance = new DominanceNogoods(store, objective, k == 1);
    // under the virtual clock its time budget counts its work alone: the time left on the wall
    // clock depends on how long reading the model took (harmony canon checked no pair in a run that
    // started 1.5 s later on a loaded processor)
    if (options.getTimeOut() > 0 && !CdclSolver.VIRTUAL_CLOCK) {
      dominance.setDeadline(System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
    }
    DominanceNogoods.Outcome o = dominance.run(sat.collectedClauses());
    boolean ok = store.consistency();
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: dominanceTime="
              + (timer.getCpuTime() - start) / 1_000_000_000.0
              + "\n%%%mzn-stat: dominanceRemoved="
              + o.removed()
              + "\n%%%mzn-stat: dominancePairs="
              + o.pairs()
              + "\n%%%mzn-stat: dominanceNogoods="
              + o.nogoods()
              + "\n%%%mzn-stat: dominanceChecked="
              + o.checked()
              + "\n%%%mzn-stat: dominanceComplete="
              + o.complete()
              + (o.skipped() != null ? "\n%% dominance: " + o.skipped() : "")
              + "\n%%%mzn-stat-end");
    }
    if (!ok) {
      throw Store.failException;
    }
  }

  /**
   * Fixes to 0 the variables of a covering objective that another variable dominates; see {@link
   * CoveringDominance}.
   *
   * @param node the solve item.
   */
  private void coveringDominance(ASTSolveItem node) {
    // the on_restart built-ins fix their outputs at the root of each run, after this rule: an
    // output in no constraint yet looks dominated, and the run that sets it to 1 fails
    if (dictionary.onRestart != null
        || !(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr)) {
      return;
    }
    IntVar objective = objectiveVariable(expr);
    if (objective == null) {
      return;
    }
    long start = timer.getCpuTime();
    CoveringDominance.Outcome o =
        CoveringDominance.run(store, sat.collectedClauses(), objective, k == 2);
    if (o == null) {
      return;
    }
    coveringFixed = o.fixed();
    boolean ok = store.consistency();
    if (options.searchStatistics() && o.fixed() > 0) {
      IO.println(
          "%%%mzn-stat: coveringCandidates="
              + o.candidates()
              + "\n%%%mzn-stat: coveringFixed="
              + o.fixed()
              + "\n%%%mzn-stat: coveringTime="
              + (timer.getCpuTime() - start) / 1_000_000_000.0
              + "\n%%%mzn-stat-end");
    }
    if (!ok) {
      throw Store.failException;
    }
  }

  /** Whether the search annotation, or one of those it sequences, branches on set variables. */
  private static boolean branchesOnSets(SimpleNode node) {
    if (node instanceof ASTAnnotation a && SET_SEARCH.equals(a.getAnnId())) {
      return true;
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      if (branchesOnSets((SimpleNode) node.jjtGetChild(i))) {
        return true;
      }
    }
    return false;
  }

  /** Whether the first value choice of the search annotation tries the largest values first. */
  private static boolean largestFirst(SimpleNode node) {
    if (node instanceof ASTScalarFlatExpr e
        && e.getIdent() != null
        && e.getIdent().startsWith("indomain")) {
      return e.getIdent().equals("indomain_max") || e.getIdent().equals("indomain_reverse_split");
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      SimpleNode child = (SimpleNode) node.jjtGetChild(i);
      if (containsIndomain(child)) {
        return largestFirst(child);
      }
    }
    return false;
  }

  private static boolean containsIndomain(SimpleNode node) {
    if (node instanceof ASTScalarFlatExpr e
        && e.getIdent() != null
        && e.getIdent().startsWith("indomain")) {
      return true;
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      if (containsIndomain((SimpleNode) node.jjtGetChild(i))) {
        return true;
      }
    }
    return false;
  }

  /** The variables named in an annotation, in order. */
  private void annotationVariables(SimpleNode node, List<Var> order) {
    if (node instanceof ASTScalarFlatExpr e) {
      if (e.getType() == 2) {
        IntVar[] a = dictionary.getVariableArray(e.getIdent());
        if (a != null) {
          order.addAll(Arrays.asList(a));
        } else if (dictionary.getVariable(e.getIdent()) != null) {
          order.add(dictionary.getVariable(e.getIdent()));
        }
      } else if (e.getType() == 3) {
        IntVar[] a = dictionary.getVariableArray(e.getIdent());
        if (a != null && e.getInt() >= 0 && e.getInt() < a.length) {
          order.add(a[e.getInt()]);
        }
      }
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      annotationVariables((SimpleNode) node.jjtGetChild(i), order);
    }
  }

  /**
   * It parses the solve part.
   *
   * @param node the current parsing node.
   * @param table the table containing all the various variable definitions encoutered thus far.
   * @param opt option specifies to flatzinc parser in respect to search (e.g. all solutions).
   */
  public void search(ASTSolveItem node, Tables table, Options opt) {

    options = opt;
    // split-bounds disjointness reasons: on for fixed search, where binpack_11 goes from 293k to
    // 7.5k failures and wide-quick at 240 s takes 0.944 of the time; off under -f, where costas
    // and blocks-world lost on three paired rounds at 600 s (total 1.038). Set before any solver
    // (root probing, decomposition bounds) explains; the copies of the decomposition bounds and
    // the store presolve derives take it from the store.
    ShiftExplanation.setSplitBounds(store, !options.freeSearch());
    store.setProofRefusal(this::proofRefused);
    initProbe();
    dictionary = table;
    output = table;
    // the steps at the root before the search stop at the time-out
    untilTimeOut(() -> rootSteps(node, opt));
    if (RucopTrace.CENSUS) {
      RucopTrace.endCensus();
    }

    if (opt.debug()) {
      failStatistics = new FailConstraintsStatistics(store);
    }

    store.setDecay(opt.getDecay());

    initNumberConstraints = store.numberConstraints();

    // Get runtime system
    Runtime runtime = Runtime.getRuntime();
    long modelMem = (runtime.totalMemory() - runtime.freeMemory()) / (1024 * 1024);

    if (opt.debug()) {
      printSearchModelDebugInfo(dictionary, modelMem);
    }

    solveKind = -1;

    if (opt.portfolioWorker() != null) {
      opt.portfolioWorker().searchStarts();
    }

    // under the virtual clock the time-outs of the searches count their work from here
    opt.startVirtualSearchClock(store);
    opt.measureVirtualTimeWith(this::virtualMillisSpent);

    int count = node.jjtGetNumChildren();
    if (count == 1) {
      searchCountOne(node);
    } else if (count == 2) {
      searchCountTwo(opt, node);
    } else if (count > 2) {
      searchCountMany(node);
    } else {
      throw new IllegalArgumentException(
          "%% Error: Not recognized structure of solve statement; compilation aborted");
    }
  }

  /**
   * The time-out of the run as given by {@link System#currentTimeMillis()}, for {@link
   * Store#consistencyUntil(long)}; under the virtual clock the end of the set-up ({@link
   * Options#setUpDeadline()}).
   *
   * @return the deadline, or 0 when there is no time-out
   */
  private long timeOutDeadline() {
    return options.setUpDeadline();
  }

  /**
   * Runs steps at the root, between the model's fixpoint and the search, with the store's
   * propagation stopping at the time-out: a constraint they post or a value they fix can start a
   * propagation that converges a step per pass (x = y and x &lt; y over floats move one ulp per
   * pass) and runs for minutes. A failure at the time-out proves nothing, so the run then ends as a
   * time-out, whatever the steps concluded from it.
   *
   * @param steps the steps, which throw FailException when the model fails
   * @throws ModelTimeOut when the propagation of a step stopped at the time-out
   */
  private void untilTimeOut(Runnable steps) {
    long deadline = timeOutDeadline();
    if (deadline == 0 || store.getConsistencyDeadline() != 0) {
      try {
        steps.run();
      } catch (FailException e) {
        // a deadline set already, or the stop of a portfolio thread, cut the propagation
        if (store.isConsistencyDeadlinePassed()) {
          throw new ModelTimeOut();
        }
        throw e;
      }
      return;
    }
    // a millisecond after the time-out: a search of a step stops at the time-out first, and so
    // knows it timed out
    store.setConsistencyDeadline(deadline + 1);
    boolean passed;
    try {
      steps.run();
    } catch (FailException e) {
      if (store.isConsistencyDeadlinePassed()) {
        throw new ModelTimeOut();
      }
      throw e;
    } finally {
      passed = store.isConsistencyDeadlinePassed();
      store.setConsistencyDeadline(0);
    }
    if (passed) {
      throw new ModelTimeOut();
    }
  }

  /**
   * Propagates the store at the root, stopping at the time-out.
   *
   * @return false when the store fails
   * @throws ModelTimeOut when the propagation stopped at the time-out
   */
  private boolean rootConsistency() {
    if (store.consistencyUntil(timeOutDeadline())) {
      return true;
    }
    if (store.isConsistencyCut()) {
      throw new ModelTimeOut();
    }
    return false;
  }

  /**
   * Propagates the store for a dive, a probe or the check of a solution made outside a search,
   * stopping at the time-out. A failure is then no proof: a dive that fails finds nothing.
   *
   * @return false when the store fails or the propagation stopped at the time-out
   */
  private boolean diveConsistency() {
    return store.consistencyUntil(timeOutDeadline());
  }

  /**
   * Tells whether the store's propagation is at a fixpoint, which a phase of the front end needs
   * before it opens a store level of its own: removing that level clears the propagation queue, so
   * propagation still queued at the root would be lost, and a constraint not yet run (a linear
   * relaxation, whose first solve is its root solve) would first run above the root instead.
   *
   * @return true when no constraint waits for its propagation, or the last propagation stopped at
   *     the time-out
   */
  private boolean propagated() {
    return !store.hasPendingConstraints() || store.isConsistencyCut();
  }

  /**
   * Runs the propagation still queued at the root, before a phase of the front end opens a store
   * level of its own: removing that level clears the propagation queue, which drops what the root
   * has not propagated yet, and a constraint not yet run makes its first call above the root (a
   * linear relaxation takes the bounds of its first solve as the root's for its cuts). Each phase
   * calls it just before it opens a level, so that a run without such a phase propagates as before.
   * A failure stays: the store fails every propagation until a level is removed, so a caller that
   * sees false opens no level, and the search reports the failure. A propagation stopped at the
   * time-out is no failure: what it left queued waits for the search, which stops at the time-out
   * too.
   *
   * @return false when the root fails
   */
  private boolean rootFixpoint() {
    if (freeSearchBuildOnly) {
      return true; // the store is the LCG solver's
    }
    if (store.isLastConsistencyFailure) {
      return false;
    }
    if (!store.hasPendingConstraints() || store.consistencyUntil(timeOutDeadline())) {
      return true;
    }
    if (store.isConsistencyCut()) {
      store.isLastConsistencyFailure = false;
      return true;
    }
    return false;
  }

  /** The steps of {@link #search} at the root, from the side components to the bounds. */
  private void rootSteps(ASTSolveItem node, Options opt) {
    solveSideComponents(node);
    ObjectivePresolve objective = objectiveRule(node);
    // the last reader of the variable and constraint items
    releaseModelItems(node);
    recordUntouched();
    if (opt.presolve() != Options.Presolve.OFF) {
      presolve(node, objective);
      if (sat.collecting() && !opt.lcg()) {
        postClausesToSat();
      }
    } else if (objective != null && store.consistency()) {
      imposeObjective(objective, store, store::impose, Constraint::removeConstraint);
    }

    // the bounds and nogoods below are optional: none starts once the time-out has passed, since
    // the search after them stops at once (on 500 variable elements at -t 2000 the dominance
    // nogoods, the cost network and the linear relaxation took a second past it); the search still
    // gets its moment, in which a first solution may come
    if (opt.timeOutPassed()) {
      return;
    }
    if (CoveringDominance.enabled() && opt.proof() == null && store.consistency()) {
      coveringDominance(node);
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (dominanceOn() && store.consistency()) {
      dominanceNogoods(node);
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (dictionary.costNetwork != null) {
      if (opt.presolve() == Options.Presolve.OFF && store.consistency()) {
        costNetworkBound(node);
      }
      dictionary.costNetwork = null;
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (ObjectiveBlockBound.on() && opt.proof() == null) {
      objectiveBlockBound(node);
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (opt.lp()) {
      imposeLinearRelaxation(node);
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (costNetworkBound != null) {
      imposeCostNetworkBound();
    }

    if (opt.timeOutPassed()) {
      return;
    }
    if (DecompositionBound.on() && opt.proof() == null) {
      decompositionBound(node);
    }
  }

  /**
   * Bounds the objective at the root by the decomposition bound of the model, when it has blocks
   * linked by counting and linear constraints ({@code -Dorg.jacop.fz.decomposition=true}).
   *
   * @param node the solve item.
   */
  private void decompositionBound(ASTSolveItem node) {
    if (!(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr) || !store.consistency()) {
      return;
    }
    IntVar objective = objectiveVariable(expr);
    if (objective == null) {
      return;
    }
    boolean maximize = k == 2;
    long timeOut = options.getTimeOut();
    DecompositionBound.Outcome o =
        DecompositionBound.run(
            store, sat.collectedClauses(), objective, maximize, List.of(), timeOut);
    if (o == null) {
      return;
    }
    decomposition = o;
    if (o.certified()) {
      int bound = (int) Math.clamp(o.bound(), Integer.MIN_VALUE + 1L, Integer.MAX_VALUE - 1L);
      store.impose(maximize ? new XlteqC(objective, bound) : new XgteqC(objective, bound));
    }
  }

  // what the decomposition bound did, for the statistics
  private DecompositionBound.Outcome decomposition;

  // what the objective block bounds did, for the statistics
  private ObjectiveBlockBound.Outcome blockBound;

  /**
   * Bounds the parts of a linear objective that belong to loosely coupled blocks of the model by
   * their least costs, see {@link ObjectiveBlockBound}.
   *
   * @param node the solve item.
   */
  private void objectiveBlockBound(ASTSolveItem node) {
    if (!(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr) || !store.consistency()) {
      return;
    }
    IntVar objective = objectiveVariable(expr);
    if (objective == null) {
      return;
    }
    List<Var> order = new ArrayList<>();
    for (int i = 0; i < node.jjtGetNumChildren() - 1; i++) {
      annotationVariables((SimpleNode) node.jjtGetChild(i), order);
    }
    blockBound =
        ObjectiveBlockBound.run(
            store, sat.collectedClauses(), objective, k == 2, order, options.getTimeOut());
  }

  // the cost network bound (-Dorg.jacop.fz.costNetwork=true), for the statistics
  private CostNetworkBound costNetworkBound;

  private boolean costNetworkPosted;

  private CostNetworkDetector costNetworkDetector;

  /**
   * Bounds the objective by the cost function network of its unary and binary cost functions
   * ({@code -Dorg.jacop.fz.costNetwork=true}), see {@link CostNetworkDetector}.
   *
   * @param node the solve item.
   */
  private void costNetworkBound(ASTSolveItem node) {
    if (!(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr)) {
      return;
    }
    IntVar objective =
        switch (expr.getType()) {
          case 0 -> dictionary.getVariable(expr.getIdent());
          case 1 -> {
            IntVar[] a = dictionary.getVariableArray(expr.getIdent());
            yield a == null ? null : a[expr.getIndex()];
          }
          default -> null;
        };
    if (objective == null) {
      return;
    }
    CostNetworkDetector d = dictionary.costNetwork;
    CostNetworkBound b = d.build(objective, k == 2, dictionary::isOutput, options.debug());
    costNetworkDetector = d;
    costNetworkBound = b;
  }

  /**
   * Posts the cost network bound when its root bound is above the bound the objective already has
   * at the root (from the linear relaxation, for example) and the network has at most
   * -Dorg.jacop.cfn.maxTerms cost terms (default 500), or always with -Dorg.jacop.cfn.gate=false. A
   * reason of the bound cites the domains of the whole network, so on large networks (frequency
   * assignment with thousands of terms) explanations grow twentyfold while the bound stays far
   * below the optimum.
   */
  private void imposeCostNetworkBound() {
    CostNetworkBound b = costNetworkBound;
    IntVar z = b.objective();
    if (!store.consistency()) {
      return;
    }
    long before = b.maximize() ? -(long) z.max() : z.min();
    b.prepare(store);
    if (!Boolean.parseBoolean(System.getProperty("org.jacop.cfn.gate", "true"))
        || b.rootBound > before
            && costNetworkDetector.terms <= Integer.getInteger("org.jacop.cfn.maxTerms", 500)) {
      store.impose(b);
      costNetworkPosted = true;
    }
  }

  /** Prints what the cost network bound did. */
  private void printCostNetworkStatistics() {
    CostNetworkDetector d = costNetworkDetector;
    if (d == null || !options.searchStatistics()) {
      return;
    }
    CostNetworkBound b = costNetworkBound;
    IO.println(
        "%%%mzn-stat: cfnTerms="
            + d.terms
            + "\n%%%mzn-stat: cfnTermsLeft="
            + d.termsLeft
            + "\n%%%mzn-stat: cfnBinaryTerms="
            + d.binaryTerms
            + "\n%%%mzn-stat: cfnHard="
            + d.hard
            + "\n%%%mzn-stat: cfnDetectTime="
            + d.seconds
            + (b == null
                ? ""
                : "\n%%%mzn-stat: cfnStartBound="
                    + (b.startBound == Long.MIN_VALUE ? "none" : sign(b.startBound))
                    + "\n%%%mzn-stat: cfnRootBound="
                    + (b.rootBound == Long.MIN_VALUE ? "none" : sign(b.rootBound))
                    + "\n%%%mzn-stat: cfnPosted="
                    + costNetworkPosted
                    + "\n%%%mzn-stat: cfnSweeps="
                    + b.sweeps
                    + "\n%%%mzn-stat: cfnMerged="
                    + b.merged
                    + "\n%%%mzn-stat: cfnPrunings="
                    + b.prunings
                    + "\n%%%mzn-stat: cfnTime="
                    + b.seconds));
  }

  // a bound of the network (of minus a maximised objective) in the objective's own direction
  private String sign(long bound) {
    if (bound == Long.MAX_VALUE) {
      return "infeasible";
    }
    return Long.toString(costNetworkBound.maximize() ? -bound : bound);
  }

  /**
   * Imposes the linear relaxation of the linear constraints of the store as a propagator (--lp),
   * with the objective of the solve item.
   *
   * @param node the solve item.
   */
  private void imposeLinearRelaxation(ASTSolveItem node) {
    IntVar objective = null;
    boolean maximize = false;
    if (node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind) {
      int k = getKind(kind.getKind());
      if (k != 0 && kind.jjtGetChild(0) instanceof ASTSolveExpr expr) {
        objective =
            switch (expr.getType()) {
              case 0 -> dictionary.getVariable(expr.getIdent());
              case 1 -> {
                IntVar[] a = dictionary.getVariableArray(expr.getIdent());
                yield a == null ? null : a[expr.getIndex()];
              }
              default -> null;
            };
        maximize = k == 2;
      }
    }
    lpObjective = objective;
    lpMaximize = maximize;
    long start = timer.getCpuTime();
    TableCliques.Result cliques = null;
    List<LinearForm> refutationClauses = List.of();
    if (options.proof() != null) {
      // a proof derives each deduction from the lines of the rows it combines: the rows of the
      // linear constraints only, with no clause rows, cliques, substitution or cuts
      linearRelaxation = LinearRelaxation.ofModel(store, objective, maximize, options.lpSimplex());
    } else {
      // under lazy clause generation the clauses go to the SAT solver, not to the store, and long
      // linear constraints are split into block sums: the relaxation gets the clauses as rows and
      // the blocks substituted back, so it has the rows of the model as without --lcg
      List<LinearForm> clauses = new ArrayList<>(dictionary.overlapUnitRows());
      if (options.lcg()) {
        for (IntVar[][] clause : sat.collectedClauses()) {
          clauses.add(clauseRow(clause[0], clause[1]));
        }
      }
      // only for a model that LCG solves, with its sets mirrored as LCG search has them: the
      // explanations of a set constraint name the atoms of the mirror, and without them a
      // failure of ElementSet had the empty explanation and refuted harmony 2024 canon
      if (options.lcg() && lcgProbe > 0 && lcgProbeEarly && lcgUnsupported(objective) == null) {
        mirrorSetVariables();
        List<LinearForm> conflicts = probeBeforeRelaxation();
        if (objective != null) {
          clauses.addAll(conflicts);
        }
      }
      // the cliques and the convex hulls of the tables, over columns of their values that the
      // relaxation alone has; only for an objective, whose bound they raise. They are tried at the
      // first solve with a share of the size cap of their own: table-layout has 172 rows of its
      // own and 2,702 table rows, which raise its root bound from 1,344 to 1,427
      if (objective != null && TABLE_CLIQUES && !dictionary.tables().isEmpty()) {
        cliques =
            TableCliques.rows(
                dictionary.tables(),
                options.lcg() ? implications(sat.collectedClauses()) : Map.of());
      }
      refutationClauses = clauses;
      linearRelaxation =
          LinearRelaxation.of(
              store,
              objective,
              maximize,
              clauses,
              cliques == null ? List.of() : cliques.all(),
              splitSums(),
              options.lpSimplex());
    }
    if (objective == null && options.proof() == null) {
      // a satisfaction model gets the value encodings for one root solve, which can refute it
      long built = System.nanoTime();
      refutation = LinearRelaxation.refutation(store, refutationClauses, splitSums());
      if (refutation == null) {
        refutation = LinearRelaxation.clauseRefutation(store, refutationClauses);
      }
      refutationBuildNanos = System.nanoTime() - built;
      if (refutation != null) {
        refutation.setTimeLimit(options.getTimeOut());
        if (options.getTimeOut() > 0 && !CdclSolver.VIRTUAL_CLOCK) {
          refutation.setDeadline(System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
        }
        store.impose(refutation);
      }
    }
    if (linearRelaxation != null) {
      linearRelaxation.setTimeLimit(options.getTimeOut());
      if (options.getTimeOut() > 0 && !CdclSolver.VIRTUAL_CLOCK) {
        linearRelaxation.setDeadline(
            System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
      }
      store.impose(linearRelaxation);
      if (lpProbeMs > 0
          && (!options.freeSearch() || FREE_LP_PROBE)
          && options.portfolioWorker == null
          && linearRelaxation.rootTrialSize() >= lpProbeSize) {
        // the root solve waits for a short search without it: see executeSearch
        linearRelaxation.suspend(true);
        lpProbing = true;
      }
      if ((TIME_INDEXED || TimeIndexedBound.ARC_FLOW) && objective != null) {
        timeIndexedBound =
            TimeIndexedBound.of(
                store,
                objective,
                maximize,
                linearRelaxation.allRows(),
                TIME_INDEXED,
                TimeIndexedBound.ARC_FLOW,
                dictionary.loadFunctions);
        if (timeIndexedBound != null) {
          store.impose(timeIndexedBound);
        }
      }
    }
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: lpTime="
              + (timer.getCpuTime() - start) / 1_000_000_000.0
              + "\n%%%mzn-stat: lpRows="
              + (linearRelaxation == null ? 0 : linearRelaxation.rows())
              + "\n%%%mzn-stat: lpUnitRows="
              + dictionary.overlapUnitRows().size()
              + "\n%%%mzn-stat: lpTableClauses="
              + (linearRelaxation == null ? 0 : linearRelaxation.tableClauses)
              + (cliques == null
                  ? ""
                  : "\n%%%mzn-stat: lpTableCliques="
                      + cliques.rows().size()
                      + "\n%%%mzn-stat: lpTableHulls="
                      + cliques.hulls().size()
                      + "\n%%%mzn-stat: lpTableColumns="
                      + (cliques.columns() + cliques.hullColumns()))
              + "\n%%%mzn-stat-end");
    }
  }

  // the implications z -> a of the binary clauses (not z or a) given to the SAT solver
  private static Map<IntVar, List<IntVar>> implications(List<IntVar[][]> clauses) {
    // in insertion order, which the lists of TableCliques follow
    Map<IntVar, List<IntVar>> implied = new LinkedHashMap<>();
    for (IntVar[][] clause : clauses) {
      if (clause[0].length == 1 && clause[1].length == 1) {
        implied.computeIfAbsent(clause[1][0], k -> new ArrayList<>()).add(clause[0][0]);
      }
    }
    return implied;
  }

  // the block sums of the split linear constraints that are still variables
  private Set<IntVar> splitSums() {
    Set<IntVar> sums = Collections.newSetFromMap(new IdentityHashMap<>());
    for (IntVar v : dictionary.splitSums()) {
      if (v != null && !v.singleton()) {
        sums.add(v);
      }
    }
    return sums;
  }

  // the clause "some positive literal is 1 or some negative literal is 0" as the row
  // sum(positive) - sum(negative) >= 1 - |negative|
  private static LinearForm clauseRow(IntVar[] positive, IntVar[] negative) {
    IntVar[] vars = new IntVar[positive.length + negative.length];
    long[] weights = new long[vars.length];
    for (int i = 0; i < positive.length; i++) {
      vars[i] = positive[i];
      weights[i] = 1;
    }
    for (int i = 0; i < negative.length; i++) {
      vars[positive.length + i] = negative[i];
      weights[positive.length + i] = -1;
    }
    return new LinearForm(vars, weights, 1L - negative.length, LinearForm.GE);
  }

  /** Prints what the decomposition bound did. */
  private void printDecompositionStatistics() {
    ObjectiveBlockBound.Outcome b = blockBound;
    if (b != null && options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: blockBoundBlocks="
              + b.blocks()
              + "\n%%%mzn-stat: blockBoundBounded="
              + b.bounded()
              + "\n%%%mzn-stat: blockBoundUncopied="
              + b.uncopied()
              + "\n%%%mzn-stat: blockBoundRaised="
              + b.raised()
              + "\n%%%mzn-stat: blockBoundTime="
              + b.millis() / 1000.0);
    }
    DecompositionBound.Outcome o = decomposition;
    if (o == null || !options.searchStatistics()) {
      return;
    }
    IO.println(
        "%%%mzn-stat: dbBlocks="
            + o.blocks()
            + "\n%%%mzn-stat: dbRows="
            + o.rows()
            + "\n%%%mzn-stat: dbIterations="
            + o.iterations()
            + "\n%%%mzn-stat: dbColumns="
            + o.columns()
            + "\n%%%mzn-stat: dbBound="
            + (o.certified() ? Long.toString(o.bound()) : "none")
            + "\n%%%mzn-stat: dbPricingTimeOuts="
            + o.pricingTimeOuts()
            + "\n%%%mzn-stat: dbTime="
            + o.millis() / 1000.0
            + (o.primal() == null
                ? ""
                : "\n%%%mzn-stat: dbPrimal="
                    + (o.primal().feasible() ? Long.toString(o.primal().cost()) : "none")
                    + "\n%%%mzn-stat: dbPrimalTime="
                    + o.primal().millis() / 1000.0));
  }

  /** Prints the counts of the linear relaxation (--lp). */
  private void printLinearRelaxationStatistics() {
    printDecompositionStatistics();
    if (refutation != null && options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: lpRefutationRows="
              + refutation.rows()
              + "\n%%%mzn-stat: lpRefutationCliques="
              + refutation.pairCliques
              + "\n%%%mzn-stat: lpRefutationCardinalities="
              + refutation.subsetCardinalities
              + "\n%%%mzn-stat: lpRefutation="
              + refutation.refutationOutcome()
              + "\n%%%mzn-stat: lpRefutationObjective="
              + refutation.hasPseudoObjective()
              + "\n%%%mzn-stat: lpRefutationKind="
              + refutation.refutationKind()
              + "\n%%%mzn-stat: lpRefutationTime="
              + (refutationBuildNanos + refutation.solveNanos) / 1e9
              + "\n%%%mzn-stat: lpRefutationSolveTime="
              + refutation.solveNanos / 1e9
              + "\n%%%mzn-stat: lpRefutationPivots="
              + refutation.pivots()
              + "\n%%%mzn-stat: lpRefutationClauseUnits="
              + refutation.clauseUnits
              + "\n%%%mzn-stat: lpRefutationClauseEquivalences="
              + refutation.clauseEquivalences);
    }
    LinearRelaxation r = linearRelaxation;
    if (r == null || !options.searchStatistics()) {
      return;
    }
    String bySource = r.sourceReport();
    if (bySource != null) {
      // -Dorg.jacop.lp.sourceStats=true: what the rows of each source gave (LpSources)
      for (String line : bySource.split("\n")) {
        int space = line.indexOf(' ');
        if (space > 0) {
          IO.println(
              "%%%mzn-stat: lpSource_"
                  + line.substring(0, space).replaceAll("\\W", "_")
                  + "="
                  + line.substring(space + 1));
        }
      }
    }
    TimeIndexedBound t = timeIndexedBound;
    if (t != null) {
      IO.println(
          "%%%mzn-stat: tiSolves="
              + t.solves
              + "\n%%%mzn-stat: tiBound="
              + t.bestBound
              + "\n%%%mzn-stat: tiColumns="
              + t.lastColumns
              + "\n%%%mzn-stat: tiRows="
              + t.lastRows
              + "\n%%%mzn-stat: tiArcs="
              + t.lastArcs
              + "\n%%%mzn-stat: tiTime="
              + t.seconds);
    }
    IO.println(
        "%%%mzn-stat: lpCalls="
            + r.calls
            + "\n%%%mzn-stat: lpPivots="
            + r.pivots()
            + "\n%%%mzn-stat: lpLimits="
            + r.limits
            + "\n%%%mzn-stat: lpAnytime="
            + r.anytimeSolves
            + "\n%%%mzn-stat: lpAnytimePrunings="
            + r.anytimePrunings
            + "\n%%%mzn-stat: lpAnytimeFailures="
            + r.anytimeFailures
            + "\n%%%mzn-stat: lpInfeasible="
            + r.infeasible
            + "\n%%%mzn-stat: lpUnproven="
            + r.unproven
            + "\n%%%mzn-stat: lpFailures="
            + r.failures
            + "\n%%%mzn-stat: lpPrunings="
            + r.prunings
            + "\n%%%mzn-stat: lpSolveTime="
            + r.solveNanos / 1e9
            + "\n%%%mzn-stat: lpColumns="
            + r.columns()
            + "\n%%%mzn-stat: lpLarge="
            + (r.largeDropped() ? "dropped" : r.large())
            + "\n%%%mzn-stat: lpProbe="
            + lpProbeState(r)
            + "\n%%%mzn-stat: lpRootTrialSize="
            + r.rootTrialSize()
            + "\n%%%mzn-stat: lpPivotWork="
            + r.pivotWork()
            + "\n%%%mzn-stat: lpSimplexRows="
            + r.simplexRows()
            + "\n%%%mzn-stat: lpLazyAdded="
            + r.lazyAdded
            + "\n%%%mzn-stat: lpLazyRemoved="
            + r.lazyRemoved
            + "\n%%%mzn-stat: lpRootBound="
            + r.rootBound
            + "\n%%%mzn-stat: lpRootExtendTime="
            + r.rootExtendNanos() / 1e9
            + "\n%%%mzn-stat: lpCuts="
            + r.cuts
            + "\n%%%mzn-stat: lpPairCliques="
            + r.pairCliques
            + "\n%%%mzn-stat: lpLeadEncodings="
            + r.leadEncodings
            + (r.leadKept ? ":kept" : "")
            + "\n%%%mzn-stat: lpValueCliques="
            + r.valueCliques
            + "\n%%%mzn-stat: lpEncodedElements="
            + r.encodedElements
            + (r.encodingsSparse ? ":sparse" : "")
            + "\n%%%mzn-stat: lpTableClauses="
            + r.tableClauses
            + "\n%%%mzn-stat: lpNearRows="
            + r.nearRows
            + "\n%%%mzn-stat: lpFoldedColumns="
            + r.foldedColumns
            + "\n%%%mzn-stat: lpRestartSolves="
            + r.restartSolves
            + "\n%%%mzn-stat: lpRootRecuts="
            + r.rootRecuts
            + "\n%%%mzn-stat: lpRestartBoundCuts="
            + r.restartBoundCuts
            + "\n%%%mzn-stat: lpRestartCutBound="
            + r.restartCutBound
            + "\n%%%mzn-stat: lpRestartBoundsLost="
            + r.restartBoundsLost()
            + "\n%%%mzn-stat: lpRootPrunings="
            + r.rootPrunings
            + "\n%%%mzn-stat: lpRootReducedSkipped="
            + r.rootReducedSkipped
            + "\n%%%mzn-stat: lpRootReducedPasses="
            + r.rootReducedPasses
            + "\n%%%mzn-stat: lpCutBound="
            + r.cutBound
            + "\n%%%mzn-stat: lpVbCuts="
            + r.vbCuts
            + "\n%%%mzn-stat: lpSparseCuts="
            + r.sparseCuts
            + "\n%%%mzn-stat: lpCapacityCuts="
            + r.capacityCuts
            + "\n%%%mzn-stat: lpTwoPathCuts="
            + r.twoPathCuts()
            + "\n%%%mzn-stat: lpArcTimeRows="
            + r.arcTimeRows
            + "\n%%%mzn-stat: lpEnergyCuts="
            + r.energyCuts
            + "\n%%%mzn-stat: lpCapacityBound="
            + r.capacityBound
            + "\n%%%mzn-stat: lpCutLimits="
            + r.cutLimits
            + "\n%%%mzn-stat: lpCutStalls="
            + r.cutStalls
            + "\n%%%mzn-stat: lpCutStallsRecovered="
            + r.cutStallsRecovered
            + "\n%%%mzn-stat: lpZeroHalfCuts="
            + r.zeroHalfCuts
            + "\n%%%mzn-stat: lpCoverCuts="
            + r.coverCuts
            + "\n%%%mzn-stat: lpDualCuts="
            + r.dualCuts
            + "\n%%%mzn-stat: lpMirSearchCuts="
            + r.mirSearchCuts
            + "\n%%%mzn-stat: lpMirSeparations="
            + r.mirSeparations
            + "\n%%%mzn-stat: lpCapacitySearchCuts="
            + r.capacitySearchCuts
            + "\n%%%mzn-stat: lpCapacitySeparations="
            + r.capacitySeparations
            + "\n%%%mzn-stat: lpBaseBound="
            + r.baseBound
            + "\n%%%mzn-stat: lpExtraRows="
            + r.extraRows
            + "\n%%%mzn-stat: lpExtraDropped="
            + r.extraDropped
            + "\n%%%mzn-stat: lpExtraSparse="
            + r.extraSparse
            + "\n%%%mzn-stat: lpProbationKept="
            + r.probationKept
            + "\n%%%mzn-stat: lpProbationShare="
            + r.probationShare
            + "\n%%%mzn-stat: lpFailingSolves="
            + r.failingSolves
            + "\n%%%mzn-stat: lpPooledExtra="
            + r.pooledExtra
            + "\n%%%mzn-stat: lpPooledCuts="
            + r.pooledCuts
            + "\n%%%mzn-stat: lpValueColumns="
            + r.valueColumns
            + "\n%%%mzn-stat: lpSimplexValueColumns="
            + r.simplexValueColumns()
            + "\n%%%mzn-stat: lpSetRows="
            + r.setRows()
            + "\n%%%mzn-stat: lpFreeColumns="
            + r.freeColumns
            + "\n%%%mzn-stat: lpSimplexFreeColumns="
            + r.simplexFreeColumns()
            + "\n%%%mzn-stat: lpAlldiffCuts="
            + r.alldiffCuts
            + "\n%%%mzn-stat: lpAlldiffBound="
            + r.alldiffBound
            + "\n%%%mzn-stat: lpAlldiffLists="
            + r.alldiffLists
            + "\n%%%mzn-stat: lpAlldiffVariantLists="
            + r.alldiffVariantLists
            + "\n%%%mzn-stat: lpAlldiffSearchCuts="
            + r.alldiffSearchCuts
            + "\n%%%mzn-stat: lpAlldiffSeparations="
            + r.alldiffSeparations
            + "\n%%%mzn-stat: lpEnergySearchCuts="
            + r.energySearchCuts
            + "\n%%%mzn-stat: lpEnergySeparations="
            + r.energySeparations
            + "\n%%%mzn-stat: lpSearchSeparationsMoved="
            + r.searchSeparationsMoved
            + "\n%%%mzn-stat: lpTreeCuts="
            + r.treeCuts
            + "\n%%%mzn-stat: lpTreeBound="
            + r.treeBound
            + "\n%%%mzn-stat: lpPartitions="
            + r.partitionConstraints()
            + "\n%%%mzn-stat: lpPartitionCuts="
            + r.partitionCuts
            + "\n%%%mzn-stat: lpPartitionBound="
            + r.partitionBound
            + "\n%%%mzn-stat: lpJumpSolves="
            + r.jumpSolves
            + "\n%%%mzn-stat: lpJumpPivots="
            + r.jumpPivots
            + "\n%%%mzn-stat: lpBasisRestores="
            + r.basisRestores
            + "\n%%%mzn-stat-end");
  }

  /**
   * The objective presolve rule: the objective, expanded through its defining equations and shifted
   * by the exactly-one sets of the model, as a redundant equation. See {@link ObjectivePresolve}.
   *
   * @param node the solve item.
   * @return the rule, or null for a satisfaction problem, an objective that is not an integer
   *     variable, or when the rule is off.
   */
  private ObjectivePresolve objectiveRule(ASTSolveItem node) {
    if (!ObjectiveDetector.enabled()
        || !(node.jjtGetChild(node.jjtGetNumChildren() - 1) instanceof ASTSolveKind kind)) {
      return null;
    }
    int k = getKind(kind.getKind());
    if (k == 0 || !(kind.jjtGetChild(0) instanceof ASTSolveExpr expr)) {
      return null;
    }
    IntVar objective =
        switch (expr.getType()) {
          case 0 -> dictionary.getVariable(expr.getIdent());
          case 1 -> {
            IntVar[] a = dictionary.getVariableArray(expr.getIdent());
            yield a == null ? null : a[expr.getIndex()];
          }
          default -> null;
        };
    if (objective == null || objective.singleton()) {
      return null;
    }
    if (modelRoot == null) {
      return null;
    }
    return new ObjectiveDetector(new Support(store, dictionary, sat), dictionary.unusedVariables)
        .collect(modelRoot, objective, k == 1);
  }

  /**
   * Objective presolve: imposes the objective, expanded through its defining equations and shifted
   * by the exactly-one sets of the model, as a redundant equation. Their degree weight is 0, so
   * static variable orders do not change.
   *
   * @param presolve the objective presolve.
   * @param target the store of the cost variables.
   * @param impose imposes a constraint.
   * @param remove removes the objective's defining constraint, replaced by the equation.
   * @return true if a constraint was imposed.
   */
  private boolean imposeObjective(
      ObjectivePresolve presolve,
      Store target,
      Consumer<Constraint> impose,
      Consumer<Constraint> remove) {
    long start = timer.getCpuTime();
    List<Constraint> reformulation = presolve.reformulate(target);
    if (reformulation.size() == 1
        && !halves(presolve, reformulation.getFirst())
        && !(presolve.contracted() > 0 && shorter(presolve, reformulation.getFirst()))) {
      // no cost variables and an equation as long as the objective's definition: the stronger root
      // bound alone did not pay on vrp under lazy clause generation (four of six instances worse);
      // an equation shortened by contracted disjunctions replaces the definition (kitchen)
      reformulation = List.of();
    }
    Constraint replaced =
        reformulation.isEmpty()
            ? null
            : objectiveDefinition(presolve.objective(), presolve, reformulation.getLast());
    if (replaced != null) {
      remove.accept(replaced);
    }
    for (Constraint c : reformulation) {
      impose.accept(c.setDegreeWeight(0));
    }
    if (!reformulation.isEmpty()) {
      objectiveCosts = presolve.costVariables().toArray(new IntVar[0]);
      objectiveMinimized = presolve.minimize();
    }
    // under presolve the rule runs every round until it imposes the equation
    if (options.searchStatistics()
        && (!reformulation.isEmpty() || options.presolve() == Options.Presolve.OFF)) {
      IO.println(
          "%%%mzn-stat: presolveObjectiveTime="
              + (timer.getCpuTime() - start) / 1_000_000_000.0
              + "\n%%%mzn-stat: presolveObjectiveExpanded="
              + (reformulation.isEmpty() ? 0 : presolve.expanded())
              + "\n%%%mzn-stat: presolveObjectiveShifted="
              + (reformulation.isEmpty() ? 0 : presolve.shifted())
              + "\n%%%mzn-stat: presolveObjectiveContracted="
              + (reformulation.isEmpty() ? 0 : presolve.contracted())
              + "\n%%%mzn-stat: presolveObjectiveReplaced="
              + (replaced == null ? 0 : 1));
    }
    return !reformulation.isEmpty();
  }

  /** True if the equation has fewer variables than the objective's definition. */
  private static boolean shorter(ObjectivePresolve presolve, Constraint equation) {
    IntVar[] vars = presolve.definitionVariables();
    return vars != null && equation.arguments().size() < vars.length;
  }

  /** True if the equation has at most half as many variables as the objective's definition. */
  private static boolean halves(ObjectivePresolve presolve, Constraint equation) {
    IntVar[] vars = presolve.definitionVariables();
    return vars != null && 2L * equation.arguments().size() <= vars.length;
  }

  /**
   * The constraint of the objective that states the objective's defining equation, if exactly one
   * constraint states it and the reformulated equation has no more variables. The reformulated
   * equation implies it, so it is replaced instead of kept next to the reformulated equation: on
   * vrp under lazy clause generation the two equations of 1,800 terms halve the node rate. A longer
   * reformulated equation, expanded through intermediate variables, is only added: on
   * routing-flexible it propagates less than the chain of definitions it expands, and replacing the
   * definition lost a proof. The constraint is matched by its relation, not by its variables: a
   * term of coefficient 0, a repeated or fixed variable makes the posted equation's variables
   * differ from the defining equation's, and the channel of the objective's value literals then had
   * those variables and was removed.
   */
  private static Constraint objectiveDefinition(
      IntVar objective, ObjectivePresolve presolve, Constraint equation) {
    IntVar[] vars = presolve.definitionVariables();
    if (vars == null || equation.arguments().size() > vars.length) {
      return null;
    }
    Constraint found = null;
    for (Constraint c : modelConstraints(objective)) {
      if (presolve.statesDefinition(c)) {
        if (found != null) {
          return null;
        }
        found = c;
      }
    }
    return found;
  }

  /** The constraints of the model over a variable, each once. */
  private static Set<Constraint> modelConstraints(IntVar v) {
    Set<Constraint> constraints = Collections.newSetFromMap(new IdentityHashMap<>());
    for (Constraint[] cs : v.dom().modelConstraints) {
      if (cs != null) {
        for (Constraint c : cs) {
          if (c != null) {
            constraints.add(c);
          }
        }
      }
    }
    return constraints;
  }

  /**
   * Derives the store to search from the loaded store. Search, annotations and the objective use
   * the derived store's variables through a mapped copy of the tables; each solution is written
   * back into the loaded variables, which the output prints.
   *
   * @param node the solve item.
   * @param objective the objective presolve rule, or null.
   */
  private void presolve(ASTSolveItem node, ObjectivePresolve objective) {
    long start = timer.getCpuTime();
    String affine = System.getProperty("jacop.presolve.affine", "on");
    Presolver presolver =
        Presolver.of(store)
            .keep(keptVariables(node))
            .checking(options.presolve() == Options.Presolve.CHECK)
            .rounds(options.presolveRounds())
            .timing(options.presolveLevel())
            // a copy that simplifies nothing only changes the search; checking mode needs the copy
            .inPlace(
                options.presolve() != Options.Presolve.CHECK
                    && !"off".equals(System.getProperty("jacop.presolve.inPlace")))
            .abortFactor(options.presolveAbort())
            .budget(presolveBudget())
            .probing(options.probe(), options.probeBudget())
            // the LCG solver explains with the trail of each variable, which a view does not have;
            // the property jacop.presolve.affine (on, aliases or off) is for measuring rule 2
            .affine(!"off".equals(affine))
            .views(!options.lcg() && !"aliases".equals(affine))
            // under LCG a variable for part of a sum shortens the explanations, so rule 8 does not
            // substitute; the property jacop.presolve.doubletons (on, off) changes the default
            .doubletons(
                "on"
                    .equals(
                        System.getProperty(
                            "jacop.presolve.doubletons", options.lcg() ? "off" : "on")));
    if (objective != null) {
      // a rule, imposed in the first round in which there is an equation: the domains narrowed by
      // earlier rounds can complete a value encoding
      boolean[] imposed = new boolean[1];
      presolver.rule(
          context -> {
            if (!imposed[0]) {
              imposed[0] =
                  imposeObjective(objective, context.store(), context::impose, context::remove);
            }
          });
    }
    Var[] frozen = frozenVariables(node);
    if (frozen != null) {
      // the frozen variables, and those the front end uses outside the constraints
      Set<Var> keep = Collections.newSetFromMap(new IdentityHashMap<>());
      keep.addAll(Arrays.asList(frozen));
      keep.addAll(Arrays.asList(keptVariables(node)));
      presolver.keep(keep.toArray(new Var[0])).solutionPreserving(false);
    }
    if (sat.collecting()) {
      // the clauses for the SAT solver of -sat or --lcg, kept outside the store
      presolver.clauses(sat.collectedClauses());
    }
    Tabling tabling = options.presolveTabling() ? new Tabling() : null;
    if (tabling != null) {
      presolver.rule(tabling);
    }
    dualReductions(presolver, node);
    CumulativeReductions cumulative = cumulativeReductions(node);
    if (cumulative != null) {
      presolver.rule(cumulative);
    }
    ImpliedConstraints implied = new ImpliedConstraints();
    if (options.presolveImplied()) {
      presolver.rule(implied);
    }
    Derivation d = presolver.presolve();
    long time = timer.getCpuTime() - start;
    if (options.searchStatistics()) {
      printPresolveStatistics(d, tabling, implied.imposed(), time, cumulative);
    }
    switch (d.outcome()) {
      case INFEASIBLE -> throw Store.failException;
      case LIVE -> {
        // a constraint that cannot be copied: the loaded store is searched
      }
      case DERIVED -> {
        VarMap map = completeMap(d);
        dictionary = dictionary.mapTo(map);
        Set<Var> untouched = Collections.newSetFromMap(new IdentityHashMap<>());
        for (Var v : untouchedBeforePresolve) {
          Var copy = d.get(v);
          if (copy != null) {
            untouched.add(copy);
          }
        }
        untouchedBeforePresolve = untouched;
        if (objectiveCosts != null) {
          // the cost variables of the objective rule are made in the loaded store
          objectiveCosts = map.get(objectiveCosts);
        }
        if (!d.relaxed().isEmpty()) {
          // half-reified Booleans: any value completes a solution, and postsolve sets them
          Set<Var> relaxed = Collections.newSetFromMap(new IdentityHashMap<>());
          d.relaxed().forEach(v -> relaxed.add(map.get(v)));
          dictionary.removeFromDefaultSearch(relaxed);
        }
        store = d.child();
        presolve = d;
      }
    }
  }

  /**
   * The time the rounds of presolve rules may take: --presolve-time, or a twentieth of the time
   * left, or unlimited without a time limit.
   */
  private long presolveBudget() {
    if (options.presolveTime() >= 0) {
      return options.presolveTime();
    }
    if (CdclSolver.VIRTUAL_CLOCK) {
      // under the virtual clock runs repeat exactly, so only the rounds end presolve: a twentieth
      // of the wall time left gave life (upTo5sec) with --presolve on 5 rounds and 17,807 probes
      // alone and 4 rounds without probing on a slow JVM
      return Long.MAX_VALUE / 1_000_000L;
    }
    long left = options.getRemainingTimeOut();
    return left > 0 ? Math.max(left / 20, 1) : Long.MAX_VALUE / 1_000_000L;
  }

  /**
   * The variables presolve must keep: the output variables, the variables named by the solve item
   * (the objective and the search annotations), and those the front end uses outside the
   * constraints (collected clauses, aliases, on_restart). The others may be eliminated.
   */
  private Var[] keptVariables(SimpleNode solveItem) {
    Set<Var> kept = Collections.newSetFromMap(new IdentityHashMap<>());
    kept.addAll(output.outputVariables);
    for (OutputArrayAnnotation a : output.outputArray) {
      Collections.addAll(kept, a.getArray());
    }
    keepNamed(solveItem, kept);
    for (IntVar[][] clause : sat.collectedClauses()) {
      Collections.addAll(kept, clause[0]);
      Collections.addAll(kept, clause[1]);
    }
    output.aliasTable.forEach(
        (k, v) -> {
          kept.add(k);
          kept.add(v);
        });
    keepOnRestart(kept);
    kept.remove(null);
    return kept.toArray(new Var[0]);
  }

  // the variables of on_restart, which the front end reads and sets outside the constraints
  private void keepOnRestart(Set<Var> kept) {
    OnRestart r = output.onRestart;
    if (r != null) {
      for (List<? extends Var> vars :
          List.of(
              r.status,
              r.solIn,
              r.solOut,
              r.solFloatIn,
              r.solFloatOut,
              r.lastValIn,
              r.lastValOut,
              r.lastValFloatIn,
              r.lastValFloatOut,
              r.uniformOut,
              r.uniformFloatOut,
              r.completeMarkers)) {
        kept.addAll(vars);
      }
    }
  }

  /** Adds the variables and arrays of variables named anywhere in a node. */
  private void keepNamed(Node node, Set<Var> kept) {
    String ident =
        switch (node) {
          case ASTScalarFlatExpr e -> e.getIdent();
          case ASTVariableExpr e -> e.getIdent();
          case ASTSolveExpr e -> e.getIdent();
          case ASTAnnExpr e -> e.getIdent();
          default -> null;
        };
    if (ident != null) {
      Tables t = output;
      for (Map<String, ? extends Var> m :
          List.of(t.variableTable, t.variableFloatTable, t.setVariableTable)) {
        if (m.get(ident) != null) {
          kept.add(m.get(ident));
        }
      }
      for (Map<String, ? extends Var[]> m :
          List.of(t.variableArrayTable, t.variableFloatArrayTable, t.setVariableArrayTable)) {
        if (m.get(ident) != null) {
          Collections.addAll(kept, m.get(ident));
        }
      }
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      keepNamed(node.jjtGetChild(i), kept);
    }
  }

  /**
   * The presolve rule for cumulative resources, or null when the system property
   * org.jacop.fz.presolveCumulative is false. Its dual fixing keeps one optimal solution but not
   * all, so it is off when several solutions are wanted (-a, -n) and when the objective is not a
   * variable it can identify.
   */
  private CumulativeReductions cumulativeReductions(ASTSolveItem node) {
    if ("false".equalsIgnoreCase(System.getProperty("org.jacop.fz.presolveCumulative"))) {
      return null;
    }
    // dual fixing follows --presolve-dual and stays off with on_restart, as the dual reductions do
    boolean dual = !options.getAll() && options.presolveDual() && dictionary.onRestart == null;
    IntVar cost = null;
    boolean localMinimize = true;
    ASTSolveKind kind = null;
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      if (node.jjtGetChild(i) instanceof ASTSolveKind k) {
        kind = k;
      }
    }
    int k = kind == null ? -1 : getKind(kind.getKind());
    if (k != 0) {
      cost = k > 0 ? objectiveVariable((ASTSolveExpr) kind.jjtGetChild(0)) : null;
      localMinimize = k == 1;
      dual &= cost != null;
    }
    CumulativeReductions rule = new CumulativeReductions(dual).objective(cost, localMinimize);
    // clauses kept for the LCG solver are not in the store
    for (IntVar[][] clause : sat.collectedClauses()) {
      rule.lock(clause[0]).lock(clause[1]);
    }
    return rule;
  }

  /**
   * Solves and fixes, before search, the independent components the objective does not depend on
   * (--components); see {@link Components}. Like the dual reductions it keeps one solution and
   * every optimum, so it stays off for several-solution satisfaction search and with on_restart,
   * and for an objective that is not an integer variable.
   */
  private void solveSideComponents(ASTSolveItem node) {
    if (!options.components() || dictionary.onRestart != null) {
      return;
    }
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(node.jjtGetNumChildren() - 1);
    int k = getKind(kind.getKind());
    IntVar cost = null;
    if (k == 0) {
      if (options.getAll() || options.getNumberSolutions() > 1) {
        return;
      }
    } else {
      cost = objectiveVariable((ASTSolveExpr) kind.jjtGetChild(0));
      if (cost == null) {
        return;
      }
    }
    if (!store.consistency()) {
      throw Store.failException;
    }
    long budget = Long.getLong("jacop.components.budget", 2000);
    // a component is searched in the order of the search annotations, then in the store's
    List<Var> order = new ArrayList<>();
    for (int i = 0; i < node.jjtGetNumChildren() - 1; i++) {
      annotationVariables((SimpleNode) node.jjtGetChild(i), order);
    }
    Components.Outcome o = Components.solveSide(store, sat.collectedClauses(), cost, order, budget);
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: components="
              + o.components()
              + "\n%%%mzn-stat: componentsSolved="
              + o.solved()
              + "\n%%%mzn-stat: componentsFixed="
              + o.fixed()
              + "\n%%%mzn-stat: componentsTimedOut="
              + o.timedOut()
              + "\n%%%mzn-stat: componentsTime="
              + o.millis());
    }
  }

  /** The integer variable of the objective, without creating one for a constant. */
  private IntVar objectiveVariable(ASTSolveExpr node) {
    if (node.getType() == 0) {
      return dictionary.getVariable(node.getIdent());
    }
    if (node.getType() == 1) {
      IntVar[] a = dictionary.getVariableArray(node.getIdent());
      return a != null ? a[node.getIndex()] : null;
    }
    return null;
  }

  /**
   * The variables whose values must be those of a solution of the loaded model: the output
   * variables, the objective and the variables of clauses posted after presolve. Returns null when
   * presolve has to keep every solution, under all-solution or several-solution satisfaction
   * search, or when an on_restart model reads variables between runs.
   */
  private Var[] frozenVariables(ASTSolveItem node) {
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(node.jjtGetNumChildren() - 1);
    int solve = getKind(kind.getKind());
    boolean severalSolutions = options.getAll() || options.getNumberSolutions() > 1;
    if (solve == 0 && severalSolutions || dictionary.onRestart != null) {
      return null;
    }
    Set<Var> frozen = Collections.newSetFromMap(new IdentityHashMap<>());
    frozen.addAll(dictionary.outputVariables);
    for (OutputArrayAnnotation a : dictionary.outputArray) {
      frozen.addAll(Arrays.asList(a.getArray()));
    }
    if (solve != 0) {
      ASTSolveExpr cost = (ASTSolveExpr) kind.jjtGetChild(0);
      if (cost.getType() == 0) {
        Var v = dictionary.getVariable(cost.getIdent());
        frozen.add(v != null ? v : dictionary.getFloatVariable(cost.getIdent()));
      } else {
        // an element of an integer array, or else of a float array: the float lookup rejects the
        // name of an integer array
        Var[] a = dictionary.getVariableArray(cost.getIdent());
        if (a == null) {
          a = dictionary.getVariableFloatArray(cost.getIdent());
        }
        if (a != null) {
          ObjectiveScaling.checkIndex(cost, a.length);
        }
        frozen.add(a[cost.getIndex()]);
      }
    }
    addSearchVariables(node, frozen);
    frozen.remove(null);
    return frozen.toArray(new Var[0]);
  }

  /**
   * Adds the variables of the search annotations: a half-reified Boolean that the search sets to
   * false no longer prunes with the negation of its constraint, so the search tree grows.
   */
  private void addSearchVariables(ASTSolveItem node, Set<Var> frozen) {
    int count = node.jjtGetNumChildren();
    if (count < 2) {
      return;
    }
    SearchItem<T> localSi = new SearchItem<>(store, dictionary);
    if (count == 2) {
      localSi.searchParameters(node, 0);
    } else {
      localSi.searchParametersForSeveralAnnotations(node, 0);
    }
    addSearchVariables(localSi, frozen);
  }

  private static void addSearchVariables(SearchItem<?> si, Set<Var> frozen) {
    if (si.vars() != null) {
      frozen.addAll(Arrays.asList(si.vars()));
    }
    if (si.getSearchItems() != null) {
      for (SearchItem<?> sub : si.getSearchItems()) {
        addSearchVariables(sub, frozen);
      }
    }
  }

  /**
   * Switches presolve's dual reductions on when the search wants one solution or an optimum: they
   * keep both but not every solution, so they stay off for all solutions of a satisfaction problem
   * (-a, -n), and with a float or constant objective. With -a an optimisation prints improving
   * solutions only, which they keep; the dominated columns may remove some of them, so they stay
   * off with -a. They stay off with on_restart too, whose built-ins fix variables from outside the
   * store, and leave alone the variables of the clauses kept for the SAT solver, which are posted
   * after presolve.
   */
  private void dualReductions(Presolver presolver, ASTSolveItem node) {
    if (!options.presolveDual() || dictionary.onRestart != null) {
      return;
    }
    ASTSolveKind kind = null;
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      if (node.jjtGetChild(i) instanceof ASTSolveKind k) {
        kind = k;
      }
    }
    if (kind == null) {
      return;
    }
    int k = getKind(kind.getKind());
    IntVar objective = null;
    if (k == 0) {
      if (options.getAll()) {
        return;
      }
    } else {
      ASTSolveExpr expr = (ASTSolveExpr) kind.jjtGetChild(0);
      if (expr.getType() == 0) {
        objective = dictionary.getVariable(expr.getIdent());
      } else if (expr.getType() == 1) {
        IntVar[] a = dictionary.getVariableArray(expr.getIdent());
        objective = a != null ? a[expr.getIndex()] : null;
      }
      if (objective == null) {
        return;
      }
    }
    presolver.dualReductions(objective, k != 2).dominatedColumns(!options.getAll());
    for (IntVar[][] clause : sat.collectedClauses()) {
      presolver.exempt(clause[0]);
      presolver.exempt(clause[1]);
    }
  }

  /**
   * The derivation's map, completed with a constant in the derived store for every variable fixed
   * or eliminated by presolve, so annotations and output arrays that name such a variable stay
   * valid. An eliminated variable becomes a constant too, so search does not branch on it;
   * postsolve gives it its value.
   */
  private static VarMap completeMap(Derivation d) {
    Map<Var, Var> fixed = new IdentityHashMap<>();
    return new VarMap() {
      @Override
      public Store target() {
        return d.child();
      }

      @Override
      @SuppressWarnings("unchecked")
      public <V extends Var> V get(V v) {
        if (v == null) {
          return null;
        }
        V copy = d.get(v);
        return copy != null ? copy : (V) fixed.computeIfAbsent(v, x -> absent(d, x));
      }
    };
  }

  /**
   * The counterpart of a variable the child has none of: a copy of a fixed variable, and a constant
   * for a variable presolve removed, whose value postsolve gives, so search does not branch on it.
   */
  private static Var absent(Derivation d, Var x) {
    if (d.entry(x) instanceof Entry.Eliminated && x instanceof IntVar v) {
      return new IntVar(d.child(), v.min(), v.min());
    }
    return x.copyTo(d.child());
  }

  /** Gives the clauses kept for the SAT solver of -sat to a SAT solver in the searched store. */
  private void postClausesToSat() {
    SatTranslation translation = new SatTranslation(store);
    translation.impose();
    for (IntVar[][] clause : sat.collectedClauses()) {
      translation.generateClause(clause[0], clause[1]);
    }
    sat.collectedClauses().clear();
  }

  private void printPresolveStatistics(
      Derivation d, Tabling tabling, int implied, long time, CumulativeReductions cumulative) {
    StringBuilder s = new StringBuilder();
    s.append("%%%mzn-stat: presolveTime=").append(time / 1_000_000_000.0).append('\n');
    s.append("%%%mzn-stat: presolveOutcome=")
        .append(d.outcome().name().toLowerCase(Locale.ROOT))
        .append('\n');
    s.append("%%%mzn-stat: presolveRounds=").append(d.rounds()).append('\n');
    int[] byTiming = d.timingRounds();
    s.append("%%%mzn-stat: presolveRoundsFast=").append(byTiming[0]).append('\n');
    s.append("%%%mzn-stat: presolveRoundsMedium=").append(byTiming[1]).append('\n');
    s.append("%%%mzn-stat: presolveRoundsExhaustive=").append(byTiming[2]).append('\n');
    Derivation.Statistics st = d.statistics();
    if (st != null) {
      s.append("%%%mzn-stat: presolveVariablesBefore=").append(st.parentVariables()).append('\n');
      s.append("%%%mzn-stat: presolveVariablesAfter=").append(st.childVariables()).append('\n');
      s.append("%%%mzn-stat: presolveConstraintsBefore=")
          .append(st.parentConstraints())
          .append('\n');
      s.append("%%%mzn-stat: presolveConstraintsAfter=").append(st.childConstraints()).append('\n');
      s.append("%%%mzn-stat: presolveEliminated=").append(d.eliminated()).append('\n');
      s.append("%%%mzn-stat: presolveSubstituted=").append(d.substitutions()).append('\n');
      s.append("%%%mzn-stat: presolveImplied=").append(implied).append('\n');
      s.append("%%%mzn-stat: presolveConstraintsSimplified=").append(st.simplified()).append('\n');
      s.append("%%%mzn-stat: presolveVariablesAliased=").append(st.aliased()).append('\n');
      s.append("%%%mzn-stat: presolveAffineSubstituted=")
          .append(d.affineSubstituted())
          .append('\n');
    }
    if (cumulative != null) {
      s.append("%%%mzn-stat: presolveCumulativeFixedStarts=")
          .append(cumulative.fixedStarts())
          .append('\n');
      s.append("%%%mzn-stat: presolveCumulativeRemovedTasks=")
          .append(cumulative.removedTasks())
          .append('\n');
      s.append("%%%mzn-stat: presolveCumulativeRemovedResources=")
          .append(cumulative.removedResources())
          .append('\n');
    }
    Derivation.DualStatistics dual = d.dualStatistics();
    if (dual != null) {
      s.append("%%%mzn-stat: presolveDualRounds=").append(dual.rounds()).append('\n');
      s.append("%%%mzn-stat: presolveDualFixed=").append(dual.fixed()).append('\n');
      s.append("%%%mzn-stat: presolveDualTightened=").append(dual.tightened()).append('\n');
      s.append("%%%mzn-stat: presolveDominated=").append(dual.dominated()).append('\n');
      s.append("%%%mzn-stat: presolveDominanceClauses=")
          .append(dual.dominanceClauses())
          .append('\n');
    }
    Derivation.ClauseStatistics cs = d.clauseStatistics();
    if (cs != null && cs.clauses() > 0) {
      s.append("%%%mzn-stat: presolveClausesBefore=").append(cs.clauses()).append('\n');
      s.append("%%%mzn-stat: presolveClausesAfter=").append(cs.clausesAfter()).append('\n');
      s.append("%%%mzn-stat: presolveClauseFixed=").append(cs.fixed()).append('\n');
      s.append("%%%mzn-stat: presolveClauseEquivalent=").append(cs.equivalent()).append('\n');
      s.append("%%%mzn-stat: presolveClauseEliminated=").append(cs.eliminated()).append('\n');
      s.append("%%%mzn-stat: presolveClauseSubsumed=").append(cs.subsumed()).append('\n');
      s.append("%%%mzn-stat: presolveClauseStrengthened=").append(cs.strengthened()).append('\n');
      s.append("%%%mzn-stat: presolveClauseBlocked=").append(cs.blocked()).append('\n');
    }
    d.timings()
        .forEach(
            (phase, t) ->
                s.append("%%%mzn-stat: presolveTime")
                    .append(Character.toUpperCase(phase.charAt(0)))
                    .append(phase, 1, phase.length())
                    .append('=')
                    .append(t / 1_000_000_000.0)
                    .append('\n'));
    d.reductions()
        .forEach(
            (rule, n) ->
                s.append("%%%mzn-stat: presolve")
                    .append(Character.toUpperCase(rule.charAt(0)))
                    .append(rule, 1, rule.length())
                    .append('=')
                    .append(n)
                    .append('\n'));
    if (tabling != null) {
      Tabling.Statistics t = tabling.statistics();
      s.append("%%%mzn-stat: presolveTables=").append(t.tables()).append('\n');
      s.append("%%%mzn-stat: presolveTabledConstraints=").append(t.replaced()).append('\n');
      s.append("%%%mzn-stat: presolveTableTuples=").append(t.tuples()).append('\n');
      s.append("%%%mzn-stat: presolveTablingNodes=").append(t.nodes()).append('\n');
    }
    for (Rule rule : d.rules()) {
      if (rule instanceof BooleanProducts p) {
        s.append("%%%mzn-stat: presolveBooleanProducts=").append(p.replaced()).append('\n');
      }
      if (rule instanceof ProbingRule p) {
        Probing.Result probed = p.result();
        s.append("%%%mzn-stat: probeTime=").append(probed.timeNanos() / 1e9).append('\n');
        s.append("%%%mzn-stat: probeProbes=").append(probed.probes()).append('\n');
        s.append("%%%mzn-stat: probeFailed=").append(probed.failed()).append('\n');
        s.append("%%%mzn-stat: probeNarrowed=").append(probed.narrowed()).append('\n');
        s.append("%%%mzn-stat: probeValuesRemoved=").append(probed.removed()).append('\n');
        s.append("%%%mzn-stat: probePasses=").append(probed.passes()).append('\n');
        s.append("%%%mzn-stat: probeExhausted=").append(probed.exhausted()).append('\n');
      }
      if (!(rule instanceof AtMostOneRule r)) {
        continue;
      }
      AtMostOnes.Statistics amo = r.statistics();
      s.append("%%%mzn-stat: presolveAtMostOnes=").append(amo.atMostOnes()).append('\n');
      s.append("%%%mzn-stat: presolveCliques=").append(amo.cliques()).append('\n');
      s.append("%%%mzn-stat: presolveExactlyOnes=").append(amo.exactlyOnes()).append('\n');
      s.append("%%%mzn-stat: presolveCliqueReplaced=").append(amo.replaced()).append('\n');
      s.append("%%%mzn-stat: presolveCliqueFixed=").append(amo.fixed()).append('\n');
    }
    s.append("%%%mzn-stat-end");
    IO.println(s.toString());
  }

  private void printSearchModelDebugInfo(Tables table, long modelMem) {
    IO.println(
        "%% Model constraints defined.\n%% Variables = "
            + store.size()
            + " and  Bool variables = "
            + dictionary.getNumberBoolVariables()
            + " of that constant variables = "
            + table.constantTable.size()
            + "\n%% Constraints = "
            + (initNumberConstraints - 1)
            + ", SAT clauses = "
            + sat.numberClauses()
            + "\n%% Memory used by the model = "
            + modelMem
            + "[MB]");
  }

  private void searchCountOne(ASTSolveItem node) {
    ASTSolveKind solve = (ASTSolveKind) node.jjtGetChild(0);
    if (pathSearch(getKind(solve.getKind()))) {
      // the cells of the values 1, 2, ... in turn, the lowest cell first: the search follows the
      // path from its first cell, and the Circuit of the successors prunes the cells it cut off
      SearchItem<T> path = new SearchItem<>(store, dictionary);
      path.inputOrderMin(dictionary.pathPositions.getFirst());
      if (options.debug()) {
        IO.println("%% numbered path search over the positions of the values");
      }
      solveKind = getKind(solve.getKind());
      annotatedSearch = path;
      run_single_search(solveKind, solve, path);
      return;
    }
    if (options.freeSearchWithoutAnnotation() && !options.complementarySearch()) {
      // nothing to follow: the model is solved as with -f
      options.freeSearch = true;
    }
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(0);
    solveKind = getKind(kind.getKind());
    run_single_search(solveKind, kind, null);
  }

  private void searchCountTwo(Options opt, ASTSolveItem node) {
    SearchItem<T> localSi = new SearchItem<>(store, dictionary);
    localSi.searchParameters(node, 0);
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(1);
    solveKind = getKind(kind.getKind());
    annotatedSearch = localSi;
    runSearchForSingleAnnotation(opt, kind, solveKind, localSi, node);
  }

  private void searchCountMany(ASTSolveItem node) {
    SearchItem<T> localSi = new SearchItem<>(store, dictionary);
    localSi.searchParametersForSeveralAnnotations(node, 0);

    ArrayList<SearchItem<T>> nsi = parseSearchAnnotations(localSi.searchSeq);

    if ((options.freeSearch() || options.lcg()) && !nsi.isEmpty()) {
      annotatedSearch = new SearchItem<>(store, dictionary);
      annotatedSearch.setSearchType(SEQ_SEARCH);
      for (SearchItem<T> se : nsi) {
        annotatedSearch.addSearch(se);
      }
    }
    if (options.freeSearch()) {
      keepAnnotationPrecision(nsi);
      ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(localSi.searchSeqSize());
      solveKind = getKind(kind.getKind());
      run_single_search(solveKind, kind, null);
      return;
    }

    if (nsi.size() == 1) {
      runSingleOrSequenceSearch(node, localSi, nsi.getFirst());
    } else {
      runSequenceSearchFromMultiple(node, localSi, nsi);
    }
  }

  /**
   * Free search does not follow the search annotation, but the precision of a float_search is part
   * of the model: it is when two floats count as equal and so how far each better solution of a
   * float objective must improve. Without it, the precision is 1e-11 and free search on
   * golden_search (maximise x - exp(x), precision 0.001) found 216,607 solutions in 3 s, each a few
   * ulps better than the last, and was still at -17.08 against the optimum -1 when the time ran
   * out. The finest precision of the annotations is used, unless --precision is given.
   */
  private void keepAnnotationPrecision(List<SearchItem<T>> items) {
    if (options.precision()) {
      return;
    }
    double precision = finestPrecision(items, Double.POSITIVE_INFINITY);
    if (precision > 0 && precision < Double.POSITIVE_INFINITY) {
      FloatDomain.setPrecision(precision);
    }
  }

  private static <T extends Var> double coarsestPrecision(List<SearchItem<T>> items, double p) {
    for (SearchItem<T> item : items) {
      if (item == null) {
        continue;
      }
      if (FLOAT_SEARCH.equals(item.type())) {
        p = Math.max(p, item.precision);
      }
      p = coarsestPrecision(item.getSearchItems(), p);
    }
    return p;
  }

  private static <T extends Var> double finestPrecision(List<SearchItem<T>> items, double p) {
    for (SearchItem<T> item : items) {
      if (item == null) {
        continue;
      }
      if (FLOAT_SEARCH.equals(item.type()) && item.precision > 0) {
        p = Math.min(p, item.precision);
      }
      p = finestPrecision(item.getSearchItems(), p);
    }
    return p;
  }

  private void runSingleOrSequenceSearch(ASTSolveItem node, SearchItem<T> si, SearchItem<T> fs) {
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(si.searchSeqSize());
    solveKind = getKind(kind.getKind());
    if (SEQ_SEARCH.equals(fs.type())) {
      run_sequence_search(solveKind, kind, fs);
    } else {
      run_single_search(solveKind, kind, fs);
    }
  }

  private void runSequenceSearchFromMultiple(
      ASTSolveItem node, SearchItem<T> si, ArrayList<SearchItem<T>> nsi) {
    ASTSolveKind kind = (ASTSolveKind) node.jjtGetChild(si.searchSeqSize());
    solveKind = getKind(kind.getKind());

    SearchItem<T> siq = new SearchItem<>(store, dictionary);
    siq.setSearchType(SEQ_SEARCH);
    for (SearchItem<T> se : nsi) {
      siq.addSearch(se);
    }
    run_sequence_search(solveKind, kind, siq);
  }

  private void runSearchForSingleAnnotation(
      Options opt, ASTSolveKind kind, int solveKind, SearchItem<T> si, SimpleNode node) {
    String searchType = si.type();
    if ("restart_none".equals(searchType)) {
      // no restarts is the search without an annotation
      run_single_search(solveKind, kind, null);
      return;
    }
    if (opt.freeSearch()) {
      keepAnnotationPrecision(List.of(si));
      boolean onRestartRestarts =
          dictionary.onRestart != null && searchType != null && searchType.startsWith("restart_");
      run_single_search(solveKind, kind, onRestartRestarts ? si : null);
      return;
    }
    if (PRIORITY_SEARCH.equals(searchType) && si.vars().length == 0) {
      // a priority search over no variable has nothing to search
      run_single_search(solveKind, kind, null);
      return;
    }
    if (INT_SEARCH.equals(searchType)
        || SET_SEARCH.equals(searchType)
        || BOOL_SEARCH.equals(searchType)
        || FLOAT_SEARCH.equals(searchType)
        || PRIORITY_SEARCH.equals(searchType)
        || WARM_START.equals(searchType)
        || (searchType != null && searchType.startsWith("restart_"))) {
      run_single_search(solveKind, kind, si);
      return;
    }
    if (SEQ_SEARCH.equals(searchType)) {
      run_sequence_search(solveKind, kind, si);
      return;
    }
    String warnType = searchType;
    if ("$expr".equals(searchType)) {
      warnType = ((ASTScalarFlatExpr) node.jjtGetChild(0).jjtGetChild(0).jjtGetChild(0)).getIdent();
    }
    FzConsole.printlnSearchWarningErr(
        "%% Warning: Not supported search annotation: \"" + warnType + "\"; ignored");
    run_single_search(solveKind, kind, null);
  }

  /**
   * Parses search annotations and filters them into a list.
   *
   * @param searchSeq the list of search items to parse
   * @return the filtered list of search items
   */
  ArrayList<SearchItem<T>> parseSearchAnnotations(ArrayList<SearchItem<T>> searchSeq) {
    ArrayList<SearchItem<T>> ns = new ArrayList<>();

    for (SearchItem<T> s : searchSeq) {
      if (!handleSearchAnnotation(s, ns)) {
        FzConsole.printlnSearchWarningErr(
            "%% Warning: Not supported search annotation: " + s.searchType + "; ignored.");
      }
    }

    return ns;
  }

  private boolean handleSearchAnnotation(SearchItem<T> s, ArrayList<SearchItem<T>> ns) {
    if ("restart_none".equals(s.searchType)) {
      return true;
    }
    if ("restart_constant".equals(s.searchType)
        || "restart_linear".equals(s.searchType)
        || "restart_geometric".equals(s.searchType)
        || "restart_luby".equals(s.searchType)) {
      // on_restart needs the restarts of the annotation, also in free search
      if (!options.freeSearch() || dictionary.onRestart != null) {
        restartCalculator = s.restartCalculator;
      }
      return true;
    }
    if ("relax_and_reconstruct".equals(s.searchType)) {
      relaxVars = s.relaxAndReconstructVariables;
      probability = s.probability;
      return true;
    }
    if (PRIORITY_SEARCH.equals(s.searchType) && s.vars().length == 0) {
      // a priority search over no variable has nothing to search, as for a single annotation
      return true;
    }
    if (SEQ_SEARCH.equals(s.searchType) && s.getSearchItems().isEmpty()) {
      // a seq_search with nothing to search (seq_search([]), or only ignored annotations) has no
      // search to chain, as for a single annotation
      return true;
    }
    if (s.searchType.endsWith("_search")) {
      ns.add(s);
      return true;
    }
    if (s.searchType.endsWith(WARM_START)) {
      ns.addFirst(s);
      return true;
    }
    return false;
  }

  @SuppressWarnings("unchecked")
  void run_single_search(int solveKind, SimpleNode kind, SearchItem<T> si) {

    singleSearch = true;

    defaultSearch = false;

    this.si = si;

    if (solveKind == 1) {
      minimize = true;
    }

    if (options.debug()) {
      printSolveKindDebug(solveKind, kind, si);
    }

    label = null;
    optimization = solveKind > 0;
    listSeqSearches = new ArrayList<>();

    label = null;
    si = applySearchItemToLabel(si);

    // Set up cost variable before sub-search setup so constraints are visible
    Var costVar = null;
    if (solveKind > 0) {
      costVar = setupCostVariable(kind, solveKind);
      if (costVar instanceof FloatVar floatCost && FLOAT_LP) {
        floatRelaxation = LinearFloatRelaxation.ofModel(store, floatCost, FLOAT_LP_ROWS);
        // the rows took the variables fixed when they were built as constants, which a fixed
        // value from the end of the float range makes no rows of the model
        floatRowsOfModel = !dictionary.declaredFloatFixed();
        if (floatRelaxation != null) {
          store.impose(floatRelaxation);
        }
      }
    }

    // adds child search for cost; to be sure that all variables get a value
    finalSearch = setSubSearchForAll(label, options);

    if (si == null) {
      defaultSearch = true;
      si = new SearchItem<>(store, dictionary);
      si.explore = COMPLETE;
      resolveLabelFromFinalSearch(finalSearch);
    } else {
      for (DepthFirstSearch<T> s : finalSearch) {
        if (s != null) {
          listSeqSearches.add(s);
        }
      }
    }

    applyHeuristicSearch(label, si);

    result = false;

    long currentTime = timer.getCpuTime();
    initTime = currentTime - startCpu;
    startCpu = currentTime;

    if (si.exploration() == null
        || COMPLETE.equals(si.exploration())
        || "lds".equals(si.exploration())
        || "credit".equals(si.exploration())) {
      FloatDomain.intervalPrint(options.getInterval()); // print intervals for float variables

      ensureAllSolutionsIfRequested(label, solveKind);

      this.si = si;

      String solveType;
      switch (solveKind) {
        case 0:
          solveType = SATISFY;
          break;
        case 1:
          solveType = MINIMIZE_LITERAL;
          break;
        case 2:
          solveType = MAXIMIZE_LITERAL;
          break;
        default:
          throw new IllegalArgumentException(
              "Not recognized or supported search strategy; compilation aborted");
      }

      result = executeSearch(label, costVar, solveType);
      if (!options.runSearch()) {
        return;
      }
    } else {
      throw new IllegalArgumentException(
          "Not recognized or supported "
              + si.exploration()
              + " search explorarion strategy ; compilation aborted");
    }

    printAnswer(
        () -> {
          if (!options.getAll() && lastSolution != null) {
            helperSolutionPrinter(lastSolution.toString());
          }

          printStatisticsForSingleSearch(false, result);
        });
  }

  /**
   * Applies the search item to set the main search label. Returns the search item to use for the
   * rest of run_single_search, or null for default/restart handling.
   */
  private SearchItem<T> applySearchItemToLabel(SearchItem<T> si) {
    if (si == null) {
      return null;
    }
    if (INT_SEARCH.equals(si.type()) || BOOL_SEARCH.equals(si.type())) {
      label = int_search(si);
    } else if (SET_SEARCH.equals(si.type())) {
      label = set_search(si);
    } else if (FLOAT_SEARCH.equals(si.type())) {
      label = float_search(si);
    } else if (PRIORITY_SEARCH.equals(si.type())) {
      label = priority_search(si);
    } else if (WARM_START.equals(si.type())) {
      label = warm_start_search(si);
    } else if (si.type().startsWith("restart_")) {
      ArrayList<SearchItem<T>> sa = new ArrayList<>();
      sa.add(si);
      parseSearchAnnotations(sa);
      return null;
    } else {
      throw new IllegalArgumentException(
          "Not recognized or supported search type \"" + si.type() + "\"; compilation aborted");
    }
    listSeqSearches.add(label);
    label.setPrintInfo(false);
    setSearchTimeout(label);
    return si;
  }

  private void resolveLabelFromFinalSearch(DepthFirstSearch<T>[] finalSearch) {
    for (int primary = 0; primary < finalSearch.length; primary++) {
      if (finalSearch[primary] != null) {
        assignLabelFromFinalSearch(finalSearch, primary);
        return;
      }
    }
  }

  private void assignLabelFromFinalSearch(DepthFirstSearch<T>[] finalSearch, int primary) {
    label = finalSearch[primary];
    listSeqSearches.add(label);
    for (int i = primary + 1; i < finalSearch.length; i++) {
      if (finalSearch[i] != null) {
        listSeqSearches.add(finalSearch[i]);
      }
    }
  }

  /**
   * Configures search to find all solutions.
   *
   * @param label the depth first search to configure
   */
  @SuppressWarnings("unchecked")
  void searchForAll(DepthFirstSearch<T> label) {

    DepthFirstSearch<T> s = label;
    DepthFirstSearch<T> parentSearch = null;
    do {
      s.getSolutionListener().recordSolutions(false);
      s.getSolutionListener()
          .searchAll(s != completionSearch && s != completionChild && s != floatCompletion);

      if (parentSearch != null) {
        s.getSolutionListener().setParentSolutionListener(parentSearch.getSolutionListener());
      }

      parentSearch = s;
      // find next search
      if (s.childSearches == null) {
        s = null;
      } else {
        s = (DepthFirstSearch<T>) s.childSearches[0];
      }
    } while (s != null);
  }

  /**
   * Prints search statistics.
   *
   * @param result whether a solution was found
   */
  public void statistics(boolean result) {

    printStatistics(false, result);
  }

  /** Prints statistics when search is interrupted. */
  public void printStatisticsIterrupt() {
    printStatistics(true, result);
  }

  /**
   * Prints search statistics.
   *
   * @param interrupted whether the search was interrupted
   * @param result whether a solution was found
   */
  public void printStatistics(boolean interrupted, boolean result) {

    if (singleSearch) {
      printStatisticsForSingleSearch(interrupted, result);
    } else {
      printStatisticsForSeqSearch(interrupted, result);
    }
  }

  /**
   * Sets timeout on a search if timeout option is configured.
   *
   * @param search the search to set timeout on
   */
  void setSearchTimeout(Search<T> search) {
    int to = options.getRemainingTimeOut();
    if (to > 0) {
      search.setTimeOutMilliseconds(to);
    }
  }

  void setSearchTimeout(RestartSearch<T> search) {
    int to = options.getRemainingTimeOut();
    if (to > 0) {
      search.setTimeOutMilliseconds(to);
    }
  }

  /**
   * Sets timeout on all searches in a list if timeout option is configured.
   *
   * @param searches the list of searches to set timeout on
   */
  void setSearchTimeout(ArrayList<Search<T>> searches) {
    int to = options.getRemainingTimeOut();
    if (to > 0) {
      for (Search<T> s : searches) {
        s.setTimeOutMilliseconds(to);
      }
    }
  }

  /**
   * Executes a search with optional restart and cost variable.
   *
   * @param label the depth first search to execute
   * @param costVar the cost variable (null for satisfy)
   * @param solveType the solve type string for debug output ("satisfy", "minimize", "maximize")
   * @return true if a solution was found, false otherwise
   */
  private boolean executeSearch(DepthFirstSearch<T> label, Var costVar, String solveType) {
    return executeSearch(label, variableSelection, costVar, solveType);
  }

  /**
   * Executes a search with optional restart and cost variable, using specified selection.
   *
   * @param label the depth first search to execute
   * @param select the choice point selector to use
   * @param costVar the cost variable (null for satisfy)
   * @param solveType the solve type string for debug output ("satisfy", "minimize", "maximize")
   * @return true if a solution was found, false otherwise
   */
  @SuppressWarnings("unchecked")
  private boolean executeSearch(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, Var costVar, String solveType) {
    if (lpProbing && !probeTakes(costVar)) {
      resumeRelaxation();
    }
    if (!options.runSearch()) {
      flatzincDfs = label;
      flatzincVariableSelection = select;
      flatzincCost = costVar;
      return false;
    }
    if (costVar instanceof IntVar cost) {
      // the root's bound, before the search: every solution has a cost of at least its minimum
      reportBound(cost.min());
    }
    try {
      if (dictionary.onRestart != null) {
        // free search runs the built-ins at the root of its own runs, which the annotation's
        // restarts limit
        boolean freeRuns = restartCalculator != null && useFreeSearchEngine(costVar);
        if (restartCalculator != null && options.lcg()) {
          // the runs search without learning: the clauses kept for the LCG solver go to the store
          if (dictionary.rootTrail != null) {
            dictionary.rootTrail.detach();
            dictionary.rootTrail = null;
          }
          postCollectedClauses();
          // a clause false at the root fails here: a restart search would forget the failure of
          // its first run and search again
          if (!rootConsistency()) {
            return false;
          }
        }
        if (!startOnRestart(freeRuns)) {
          return false;
        }
        if (freeRuns) {
          return executeFreeSearch(costVar);
        }
        if (restartCalculator != null) {
          // the runs of the restart search are where on_restart fixes its variables
          return executeRestartSearch(label, select, costVar, solveType);
        }
      }
      if (progressionSearch(costVar)) {
        return executeProgressionSearch(label, costVar, solveType);
      }
      if (cliqueSearch(costVar)) {
        return executeCliqueSearch(label, select, costVar, solveType);
      }
      if (useLcg(costVar)) {
        if (RucopTrace.LCG_PLAIN) {
          return executePlainLcg(costVar);
        }
        fixedLabel = label;
        fixedSelect = select;
        fixedSolveType = solveType;
        if (freeSearchFirst(costVar)) {
          return freeSearch.getSolutions() > 0;
        }
        if (fixedSearchFirst(label, select, costVar, solveType)) {
          return numberSolutions > 0;
        }
        return executeLcgSearch(costVar);
      }
      if (lpProbing && useFreeSearchEngine(costVar)) {
        resumeRelaxation();
      }
      if (useFreeSearchEngine(costVar)) {
        return executeFreeSearch(costVar);
      }
      if (restartCalculator != null) {
        return executeRestartSearch(label, select, costVar, solveType);
      }
      if (lpProbing) {
        return executeProbeSearch(label, select, costVar, solveType);
      }
      return executeNonRestartSearch(label, select, costVar, solveType);
    } catch (NumberSolutionsReached _) {
      return numberSolutions > 0;
    }
  }

  /**
   * Prepares MiniZinc's on_restart built-ins before the search. Without restarts there is a single
   * run, so their variables are fixed for good, as in the first run of a restart search.
   *
   * @param runs true when the search runs the built-ins at the root of each of its runs.
   * @return false if fixing them fails.
   */
  private boolean startOnRestart(boolean runs) {
    OnRestart onRestart = dictionary.onRestart;
    // the values of the built-ins before the first solution are those of the root's fixpoint
    if (!rootFixpoint()) {
      return false;
    }
    onRestart.impose(store);
    if (runs || restartCalculator != null) {
      return true;
    }
    try {
      onRestart.restart(store, RestartHook.START);
    } catch (FailException _) {
      store.clearChanged();
      return false;
    }
    return rootConsistency();
  }

  /**
   * Whether a model without an annotation searches the path of a numbering ({@link
   * org.jacop.fz.constraints.NumberedPathDetector}): one solution of a satisfaction model with one
   * such path, not under -f, without on_restart built-ins. On the Hidato-table instances of the
   * XCSP 2022 competition, which give no cell (a Hamiltonian path of the king's graph), the 12x12,
   * 14x14 and 15x15 grids take 3-4 s instead of 30-590 s with the Circuit alone. The system
   * property org.jacop.fz.numberedPath.search=false keeps the default search.
   */
  private boolean pathSearch(int kind) {
    return dictionary.pathPositions.size() == 1
        && kind == 0
        && !options.freeSearch()
        && !options.getAll()
        && options.getNumberSolutions() <= 1
        && dictionary.onRestart == null
        && options.proof() == null
        && !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.numberedPath.search"));
  }

  /**
   * Whether the search is the branching of a tiling by arithmetic progressions ({@link
   * org.jacop.fz.constraints.ProgressionTilingDetector}): one solution of a satisfaction model
   * without an annotation to follow (or under -f), without on_restart built-ins. The system
   * property org.jacop.fz.progressionTiling.search=false keeps the default search.
   */
  private boolean progressionSearch(Var costVar) {
    return dictionary.progressionTiling != null
        && costVar == null
        && options.freeSearch()
        && !options.getAll()
        && options.getNumberSolutions() <= 1
        && dictionary.onRestart == null
        && options.proof() == null
        && !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.progressionTiling.search"));
  }

  /**
   * Whether the search is the branching of maximum clique algorithms ({@link
   * org.jacop.search.MaxCliqueSelect}): a model of maximum clique and nothing else, maximized
   * without an annotation to follow (or under -f), without LCG, restarts or on_restart built-ins.
   * The system property org.jacop.fz.maxClique.search=false keeps the default search.
   */
  private boolean cliqueSearch(Var costVar) {
    return dictionary.maxClique != null
        && costVar != null
        && options.freeSearch()
        && !options.lcg()
        && dictionary.onRestart == null
        && restartCalculator == null
        && options.proof() == null
        && org.jacop.fz.constraints.MaxCliqueDetector.searches();
  }

  /**
   * Branch and bound of maximum clique: the vertex of the last color class first, at 1 first, as
   * MCQ and MCS do, under the bound of {@link org.jacop.constraints.MaxCliqueBound}.
   */
  @SuppressWarnings("unchecked")
  private boolean executeCliqueSearch(
      DepthFirstSearch<T> label, SelectChoicePoint<T> labelSelect, Var costVar, String type) {
    if (options.debug()) {
      IO.println("%% maximum clique search over " + dictionary.maxClique.x.length + " vertices");
    }
    org.jacop.search.MaxCliqueSelect clique =
        new org.jacop.search.MaxCliqueSelect(dictionary.maxClique);
    // then the variables of the search it replaces, such as an output variable that no
    // constraint touches, or a solution would print them unassigned
    SelectChoicePoint<? extends Var> select =
        cliqueLeavesOut(labelSelect) ? new SequenceSelect(List.of(clique, labelSelect)) : clique;
    if (!"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.maxClique.greedy"))) {
      // the greedy clique is the incumbent of a run from the root: as the top decisions of the
      // tree, its vertices of large degree keep the search away from the hidden clique of brock
      int[] greedy = dictionary.maxClique.greedyClique();
      clique.firstDive(greedy);
      if (options.debug()) {
        IO.println("%% greedy clique of " + greedy.length + " vertices for the first run");
      }
      restartCalculator = new org.jacop.search.restart.FirstRunCalculator(0);
      return executeRestartSearch(label, (SelectChoicePoint<T>) select, costVar, type);
    }
    return executeNonRestartSearch(label, (SelectChoicePoint<T>) select, costVar, type);
  }

  // whether the given search has a variable other than the vertices and the size of the clique
  private boolean cliqueLeavesOut(SelectChoicePoint<T> labelSelect) {
    if (labelSelect == null) {
      return false;
    }
    Set<Var> vertices = Collections.newSetFromMap(new IdentityHashMap<>());
    vertices.addAll(Arrays.asList(dictionary.maxClique.x));
    vertices.add(dictionary.maxClique.sum);
    for (Var v : labelSelect.getVariablesMapping().keySet()) {
      if (!v.singleton() && !vertices.contains(v)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Searches a tiling by arithmetic progressions: each start in the order of the starts at its
   * smallest value, which is the first value no fixed progression covers, then its gap at a random
   * value that places its terms on free cells, under Luby restarts of 100 failures, without LCG. On
   * the 24 XCSP3 PerfectRythmicTiling instances of the 2026 competition it finds 15 tilings in 600
   * s instead of 9 (n = 80 in 47 to 426 s), the default search under LCG none for n = 80: the
   * conflicts of the cover give long reasons (50 atoms) and the run reaches 2,000 nodes per second
   * instead of 100,000.
   */
  @SuppressWarnings("unchecked")
  private boolean executeProgressionSearch(DepthFirstSearch<T> label, Var costVar, String type) {
    org.jacop.fz.constraints.ProgressionTilingDetector.Tiling tiling = dictionary.progressionTiling;
    IO.println(
        "%% progression tiling search: "
            + tiling.starts().length
            + " progressions of "
            + tiling.terms()
            + " terms, without LCG");
    if (options.lcg()) {
      if (dictionary.rootTrail != null) {
        dictionary.rootTrail.detach();
        dictionary.rootTrail = null;
      }
      postCollectedClauses();
    }
    List<SelectChoicePoint<? extends Var>> selects = new ArrayList<>();
    ProgressionGapIndomain gapValue = new ProgressionGapIndomain(tiling);
    for (int i = 0; i < tiling.starts().length; i++) {
      selects.add(new SimpleSelect<>(new IntVar[] {tiling.starts()[i]}, null, new IndomainMin<>()));
      selects.add(new SimpleSelect<>(new IntVar[] {tiling.gaps()[i]}, null, gapValue));
    }
    List<IntVar> rest = new ArrayList<>();
    List<SetVar> sets = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof IntVar x && !x.singleton()) {
        rest.add(x);
      } else if (store.vars[i] instanceof SetVar s && !s.singleton()) {
        sets.add(s);
      }
    }
    if (!rest.isEmpty()) {
      selects.add(new SimpleSelect<>(rest.toArray(new IntVar[0]), null, new IndomainMin<>()));
    }
    // the set variables of the model too, or a solution would print them unassigned
    if (!sets.isEmpty()) {
      selects.add(new SimpleSelect<>(sets.toArray(new SetVar[0]), null, new IndomainSetMin<>()));
    }
    restartCalculator = new LubyCalculator(100);
    return executeRestartSearch(
        label, (SelectChoicePoint<T>) new SequenceSelect(selects), costVar, type);
  }

  private boolean useLcg(Var costVar) {
    if (!options.lcg()) {
      if (options.lcgIgnored() != null) {
        // turned off before the model was built
        reportLcgIgnored(options.lcgIgnored());
      }
      return false;
    }
    String unsupported = lcgUnsupported(costVar);
    if (unsupported != null) {
      reportLcgIgnored(unsupported);
      if (dictionary.rootTrail != null) {
        dictionary.rootTrail.detach();
        dictionary.rootTrail = null;
      }
      postCollectedClauses();
      return false;
    }
    checkProofFiles();
    mirrorSetVariables();
    return true;
  }

  /**
   * Under --proof, opens the two files the LCG search will write, before it: a file that cannot be
   * opened (a missing directory, a name too long) is reported, and the search goes on as without
   * --proof.
   */
  private void checkProofFiles() {
    if (options.proof() == null) {
      return;
    }
    String error = proofFileError(options.proof() + ".opb");
    if (error == null) {
      error = proofFileError(options.proof() + ".pbp");
    }
    if (error != null) {
      IO.println("%% --proof: no proof written, " + error);
      options.dropProof();
      if (dictionary.rootTrail != null) {
        dictionary.rootTrail.detach();
        dictionary.rootTrail = null;
      }
    }
  }

  // why a file cannot be opened for writing, or null; it is opened without being changed: an
  // existing file is opened for appending, a new one is deleted again, and what is no file (a
  // device, a pipe) is left to the search
  private static String proofFileError(String name) {
    Path path;
    try {
      path = Path.of(name);
    } catch (InvalidPathException e) {
      return e.getMessage();
    }
    if (Files.exists(path) && !Files.isRegularFile(path)) {
      return null;
    }
    boolean existed = Files.exists(path, LinkOption.NOFOLLOW_LINKS);
    try {
      new FileOutputStream(name, true).close();
      if (!existed) {
        Files.delete(path);
      }
    } catch (FileNotFoundException e) {
      return e.getMessage();
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
    return null;
  }

  /**
   * Under --proof, the LCG solver of this search refuses a proof of a model with a constraint the
   * OPB model cannot state ({@link Store#setProofRefusal}), once it has closed both files with
   * nothing written to them: the files are deleted. Refused by {@link LcgSolver#setProof}, before
   * the search, the run writes no proof and goes on as without --proof; refused once the search has
   * started, the search ends with the solver's exception.
   */
  private void proofRefused(String reason) {
    if (options.proof() == null) {
      return;
    }
    Constraints.deleteProofFiles(options.proof());
    if (lcg.proof() != null) {
      // the search has started: the exception reports it
      return;
    }
    IO.println("%% --proof: no proof written, " + reason);
    options.dropProof();
    if (dictionary.rootTrail != null) {
      dictionary.rootTrail.detach();
      dictionary.rootTrail = null;
    }
  }

  private void reportLcgIgnored(String reason) {
    IO.println("%% --lcg ignored: " + reason);
    if (options.proof() != null) {
      IO.println("%% --proof ignored: it needs --lcg");
    }
  }

  // whether mirrorSetVariables ran: early probing mirrors the sets before LCG search does
  private boolean setsMirrored;

  /**
   * Mirrors every set variable by integer variables, the membership of its elements and its
   * cardinality, whose atoms stand for the set in the explanations of the set constraints.
   */
  private void mirrorSetVariables() {
    if (setsMirrored) {
      return;
    }
    setsMirrored = true;
    List<SetVar> sets = new ArrayList<>();
    // sets whose constraints a reformulation replaced need no literals, unless a constraint was
    // posted on them since
    Set<Var> unused = new HashSet<>(dictionary.unusedVariables);
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof SetVar s
          && !s.singleton()
          && s.lcgMirror() == null
          && (!unused.contains(s) || s.sizeConstraints() > 0)) {
        sets.add(s);
      }
    }
    for (SetVar s : sets) {
      store.impose(new SetMirror(s));
    }
    dropProofOverChangedSets();
  }

  /**
   * Under --proof, writes no proof when a set is not stated as declared ({@link
   * Tables#setsNotStatedAsDeclared}); the search goes on as without --proof.
   */
  private void dropProofOverChangedSets() {
    if (options.proof() == null) {
      return;
    }
    String reason = dictionary.setsNotStatedAsDeclared(store);
    if (reason == null) {
      return;
    }
    IO.println("%% --proof: no proof written, " + reason);
    options.dropProof();
    if (dictionary.rootTrail != null) {
      dictionary.rootTrail.detach();
      dictionary.rootTrail = null;
    }
  }

  /**
   * Imposes the clauses kept for the LCG solver as constraints, when the model is solved without
   * it.
   */
  private void postCollectedClauses() {
    for (IntVar[][] clause : sat.collectedClauses()) {
      store.impose(new BoolClause(clause[0], clause[1]));
    }
    sat.collectedClauses().clear();
  }

  private String lcgUnsupported(Var costVar) {
    if (enumerating(costVar)) {
      if (!options.lcgEnumerates()) {
        return "all solutions are not supported";
      }
      String unprinted = unblockedOutput();
      if (unprinted != null) {
        return unprinted;
      }
    }
    if (costVar != null && !(costVar instanceof IntVar)) {
      return "the objective is not an integer variable";
    }
    for (int i = 0; i < store.size(); i++) {
      if (!(store.vars[i] instanceof IntVar) && !(store.vars[i] instanceof SetVar)) {
        return "the model has float variables";
      }
    }
    for (int i = 0; i < store.size(); i++) {
      // LCG mirrors every element a set may still take by a 0/1 variable
      if (store.vars[i] instanceof SetVar s
          && (long) s.domain.lub().getSize() - s.domain.glb().getSize() > MAX_MIRRORED_ELEMENTS) {
        return "a set variable has more than " + MAX_MIRRORED_ELEMENTS + " open elements";
      }
    }
    return null;
  }

  private static final boolean NO_ENUMERATED_COMPLETION =
      !"on".equals(System.getProperty("jacop.lcg.enumCompletion", "off"));

  /**
   * Whether the search prints many solutions of a satisfaction model (-a, or -n N with N &gt; 1),
   * which LCG enumerates with blocking clauses over the printed variables.
   */
  private boolean enumerating(Var costVar) {
    return costVar == null && (options.getAll() || options.getNumberSolutions() > 1);
  }

  // the variables the detectors dropped that LCG skips: not those that symmetry breaking
  // constrained since, which it must decide. The detectors took all of them out of the default
  // search, so the completion search of depth-first search labels none of them either way, which
  // is sound: their store values are not those of the parsed model, so the other variables form a
  // solution whether or not a symmetry breaking constraint over them holds
  private List<Var> lcgUnusedVariables() {
    if (dictionary.symmetryConstrained.isEmpty()) {
      return dictionary.unusedVariables;
    }
    Set<Var> constrained = Collections.newSetFromMap(new IdentityHashMap<>());
    constrained.addAll(dictionary.symmetryConstrained);
    return dictionary.unusedVariables.stream().filter(v -> !constrained.contains(v)).toList();
  }

  // the variables that became aliases of others (an equality of common subexpressions) and are in
  // no constraint, not printed, not the objective, not in on_restart nor in a collected clause: LCG
  // branched on each of them once every other variable was fixed, with a scan of the variables per
  // decision, quadratic in a chain of equalities
  private List<IntVar> unconstrainedAliases() {
    Set<Var> kept = Collections.newSetFromMap(new IdentityHashMap<>());
    kept.addAll(printedVariables());
    // after presolve the aliases are the child's variables, and so are its printed ones: a printed
    // variable merged with its alias is in no constraint once the others are fixed
    kept.addAll(dictionary.outputVariables);
    for (OutputArrayAnnotation a : dictionary.outputArray) {
      kept.addAll(Arrays.asList(a.getArray()));
    }
    kept.add(costVariable);
    kept.add(objectiveVariable);
    keepOnRestart(kept);
    for (IntVar[][] clause : sat.collectedClauses()) {
      Collections.addAll(kept, clause[0]);
      Collections.addAll(kept, clause[1]);
    }
    List<IntVar> aliases = new ArrayList<>();
    dictionary.aliasTable.forEach(
        (x, target) -> {
          if (unusedAlias(x, target, kept)) {
            aliases.add(x);
          }
        });
    return aliases;
  }

  /**
   * Whether an alias is left out of LCG and of the LP probe as an unused variable: it is not fixed,
   * in no constraint, not kept (printed, the objective, in on_restart or in a collected clause),
   * and not the integer of a bool2int, an alias of its Boolean. Those integers stay variables of
   * LCG's branching, as they were before the aliases of equalities left it: taking them out too
   * changed the activity branching of every model with bool2int. With -f, mqueens n11 (MiniZinc
   * Challenge 2014) then made more conflicts on 15 of 18 seeds (57,000 instead of 35,000 on average
   * over 12 of them) and at 60 s gave way to search without learning at the speed check (10 to 50 s
   * instead of 5 to 10 s); under the virtual clock (240 s) mapping mesh_star_mpeg lost its proof,
   * celar graph11 ended at 198,651 instead of 111,094 and skill_allocation_mzn_5d_1 took 11,631
   * nodes instead of 6,434.
   *
   * @param alias the variable that is an alias
   * @param target the variable it is an alias of
   * @param kept the variables that stay variables of the solver
   * @return true if the alias is an unused variable of LCG
   */
  static boolean unusedAlias(IntVar alias, IntVar target, Set<Var> kept) {
    return !alias.singleton()
        && alias.dom().sizeConstraints() == 0
        && !kept.contains(alias)
        && !(target instanceof BooleanVar);
  }

  // the printed variables: the output variables and the arrays of the output
  private List<Var> printedVariables() {
    List<Var> printed = new ArrayList<>(output.outputVariables);
    for (OutputArrayAnnotation a : output.outputArray) {
      printed.addAll(Arrays.asList(a.getArray()));
    }
    return printed;
  }

  /**
   * Why LCG cannot tell the solutions apart by blocking clauses over the printed variables, or null
   * when it can: every unfixed printed variable must be an integer or set variable of the store
   * that some constraint uses, so that its value in a solution is the solver's.
   */
  private String unblockedOutput() {
    if (presolve != null || options.portfolioWorker() != null || options.proof() != null) {
      return "all solutions are not supported with presolve, -p or --proof";
    }
    Set<Var> unused = new HashSet<>(dictionary.unusedVariables);
    for (Var v : printedVariables()) {
      if (v.singleton()) {
        continue;
      }
      // Boolean variables are not in the store's array, the others are
      int at = v.index();
      boolean inStore =
          v instanceof BooleanVar b
              ? b.getStore() == store
              : at >= 0 && at < store.size() && store.vars[at] == v;
      if (!(v instanceof IntVar || v instanceof SetVar) || !inStore || unused.contains(v)) {
        return "all solutions are not supported: output " + v.id() + " is not a solver variable";
      }
    }
    return null;
  }

  // the integer variables whose values tell two solutions apart: the printed integer variables and
  // the members of the printed sets, by their mirrors
  private List<IntVar> enumeratedVariables() {
    recordEnumeration();
    List<IntVar> vars = new ArrayList<>();
    for (Var v : printedVariables()) {
      if (v.singleton()) {
        continue;
      }
      if (v instanceof IntVar x) {
        vars.add(x);
      } else if (v instanceof SetVar set && set.lcgMirror() != null) {
        vars.addAll(Arrays.asList(set.lcgMirror().mirrorVariables()));
      }
    }
    return vars;
  }

  // the most elements of a set variable that LCG mirrors by 0/1 variables
  static final int MAX_MIRRORED_ELEMENTS = 1 << 20;

  // -Djacop.lcg.probe=share: root probing of the 0/1 variables and small domains before LCG
  // search, for at most this share of the time left; 0 is off, the default of model search
  // the share of free search (-f) when jacop.lcg.probe is not given, with a cap of
  // FREE_PROBE_CAP ms: java-routing of the MiniZinc Challenge proves 8 of 10 instances in 240 s
  // instead of 5, as probing finds the parity of the positions of the stops and the stops that
  // cannot follow each other, which propagation does not; the 62 instances of wide-quick take 9 %
  // less time in all (2,609 s instead of 2,866 s), most of it one instance. Without the cap the 2 %
  // took up to 12 s of a 600 s run on easy instances
  private static final double FREE_PROBE = 0.02;

  private static final long FREE_PROBE_CAP = 1_000L;

  private double lcgProbe;

  private long lcgProbeCap;

  // sets the share and cap of root probing from the options and the properties;
  // -Djacop.lcg.probe.cap=ms is the most time root probing takes, whatever its share (0 is no cap,
  // FREE_PROBE_CAP for the default probing of free search)
  private void initProbe() {
    String share = System.getProperty("jacop.lcg.probe");
    Long cap = Long.getLong("jacop.lcg.probe.cap");
    if (share != null) {
      lcgProbe = Double.parseDouble(share);
      lcgProbeCap = cap == null ? 0L : cap;
    } else if (options.freeSearch()) {
      lcgProbe = FREE_PROBE;
      lcgProbeCap = cap == null ? FREE_PROBE_CAP : cap;
    }
  }

  // the time root probing may take, in nanoseconds: its share of the time left, at most the cap
  /**
   * The time root probing takes its share of, in milliseconds: the time left, or under the virtual
   * clock, which counts the solver's work only, the whole time-out. The time left on the wall clock
   * depends on how long building the model took, so that runs with the same flags probed for
   * different budgets (2021 mapping mesh_star_mpeg: 54 to 66 probes) and then searched differently.
   *
   * @return the time, or a minute without a time-out
   */
  private long probeTimeLeft() {
    if (options.getTimeOut() <= 0) {
      return 60_000L;
    }
    return CdclSolver.VIRTUAL_CLOCK ? options.getTimeOut() : options.getRemainingTimeOut();
  }

  private long probeBudget(long leftMillis) {
    long nanos = (long) (lcgProbe * leftMillis * 1_000_000L);
    return lcgProbeCap > 0 ? Math.min(nanos, lcgProbeCap * 1_000_000L) : nanos;
  }

  // -Djacop.lcg.probe.delay=share: probe between runs of the search from the root, once this share
  // of the time limit has passed, instead of before the search
  private final double lcgProbeDelay =
      Double.parseDouble(System.getProperty("jacop.lcg.probe.delay", "0"));

  // -Djacop.lcg.probe.only=true: stop after root probing, to measure its reach
  private final boolean lcgProbeOnly = Boolean.getBoolean("jacop.lcg.probe.only");

  // -Djacop.lcg.probe.lp=none|facts|cliques, with probe.only: the root bound of a relaxation built
  // again after probing, on the probed domains (facts) and also with the conflicts that probing
  // found as rows that PairCliques merges into cliques (cliques)
  // the objective of the relaxation imposed with --lp, and its sense
  private IntVar lpObjective;
  private boolean lpMaximize;

  private final String lcgProbeLp = System.getProperty("jacop.lcg.probe.lp", "none");

  // measures the root bound of a relaxation built after probing (probe.only runs)
  private void probedRootBound() {
    IntVar objective = lpObjective;
    if (objective == null || objective.singleton()) {
      return;
    }
    double before = linearRelaxation == null ? Double.NaN : linearRelaxation.rootBound;
    List<LinearForm> rows = new ArrayList<>();
    for (IntVar[][] clause : sat.collectedClauses()) {
      rows.add(clauseRow(clause[0], clause[1]));
    }
    int conflictRows = 0;
    if ("cliques".equals(lcgProbeLp)) {
      List<LinearForm> conflicts = conflictRows(lcg);
      rows.addAll(conflicts);
      conflictRows = conflicts.size();
    }
    long start = System.nanoTime();
    LinearRelaxation probed =
        LinearRelaxation.of(
            store, objective, lpMaximize, rows, List.of(), splitSums(), options.lpSimplex());
    double after = Double.NaN;
    boolean infeasible = false;
    if (probed != null) {
      store.impose(probed);
      infeasible = !store.consistency();
      after = probed.rootBound;
    }
    IO.print(
        "%%%mzn-stat: lcgProbeLpBefore="
            + before
            + "\n%%%mzn-stat: lcgProbeLpAfter="
            + after
            + "\n%%%mzn-stat: lcgProbeLpInfeasible="
            + infeasible
            + "\n%%%mzn-stat: lcgProbeLpConflictRows="
            + conflictRows
            + "\n%%%mzn-stat: lcgProbeLpPairCliques="
            + (probed == null ? 0 : probed.pairCliques)
            + "\n%%%mzn-stat: lcgProbeLpRows="
            + (probed == null ? 0 : probed.rows())
            + "\n%%%mzn-stat: lcgProbeLpTime="
            + (System.nanoTime() - start) / 1e9
            + "\n");
  }

  // the conflicts x = a, y = b that probing found, as rows [x = a] + [y = b] <= 1 ([x = 0] as 1 -
  // x)
  private static List<LinearForm> conflictRows(LcgSolver solver) {
    List<LinearForm> rows = new ArrayList<>();
    List<IntVar[]> pairs = solver.probeConflicts();
    List<int[]> values = solver.probeConflictValues();
    for (int k = 0; k < pairs.size(); k++) {
      IntVar x = pairs.get(k)[0];
      IntVar y = pairs.get(k)[1];
      if (x.singleton() || y.singleton()) {
        continue;
      }
      int a = values.get(k)[0];
      int b = values.get(k)[1];
      long c = 1L - (a == 0 ? 1 : 0) - (b == 0 ? 1 : 0);
      rows.add(
          new LinearForm(
              new IntVar[] {x, y},
              new long[] {a == 1 ? 1 : -1, b == 1 ? 1 : -1},
              c,
              LinearForm.LE));
    }
    return rows;
  }

  // -Djacop.lcg.probe.early=true: probe the root before the linear relaxation is built, with a
  // solver of its own, so that the relaxation has the probed domains and the conflicts that probing
  // found as rows, merged into cliques (PairCliques); the search's solver does not probe again
  private final boolean lcgProbeEarly = Boolean.getBoolean("jacop.lcg.probe.early");

  // the solver of early probing, for its statistics, and whether probing refuted the root
  private LcgSolver earlyProber;
  private boolean probeRefuted;

  /**
   * Probes the root with a solver of its own, before the linear relaxation is built (see {@link
   * #lcgProbeEarly}). The solver is released after probing; the facts stay in the store's domains.
   *
   * @return the conflicts as rows, for the relaxation
   */
  private List<LinearForm> probeBeforeRelaxation() {
    LcgSolver early = new LcgSolver(store);
    for (IntVar[][] clause : sat.collectedClauses()) {
      early.addClause(clause[0], clause[1]);
    }
    if (options.getTimeOut() > 0 && CdclSolver.VIRTUAL_CLOCK) {
      early.sat().setDeadline(early.sat().now() + options.getTimeOut() * 1_000_000L);
    } else if (options.getTimeOut() > 0) {
      early.sat().setDeadline(early.sat().now() + options.getRemainingTimeOut() * 1_000_000L);
    }
    early.keepProbeConflicts(Integer.getInteger("jacop.lcg.probe.conflicts", 100_000));
    probeRefuted = !early.probeRoot(probeBudget(probeTimeLeft()));
    List<LinearForm> rows =
        probeRefuted
            ? List.of()
            : ConflictCliques.rows(early.probeConflicts(), early.probeConflictValues(), 50_000);
    early.release();
    earlyProber = early;
    return rows;
  }

  private void printProbeStatistics(LcgSolver lcg) {
    if (!options.getStatistics()) {
      return;
    }
    IO.print(
        "%%%mzn-stat: lcgProbeBooleans="
            + lcg.probeBooleans
            + "\n%%%mzn-stat: lcgProbeProbes="
            + lcg.probeProbes
            + "\n%%%mzn-stat: lcgProbeFailed="
            + lcg.probeFailed
            + "\n%%%mzn-stat: lcgProbeLifted="
            + lcg.probeLifted
            + "\n%%%mzn-stat: lcgProbeFixedBefore="
            + lcg.probeFixedBefore
            + "\n%%%mzn-stat: lcgProbeFixedBooleans="
            + lcg.probeFixedBooleans
            + "\n%%%mzn-stat: lcgProbeValueVariables="
            + lcg.probeValueVariables
            + "\n%%%mzn-stat: lcgProbeValues="
            + lcg.probeValues
            + "\n%%%mzn-stat: lcgProbeValuesRemoved="
            + lcg.probeValuesRemoved
            + "\n%%%mzn-stat: lcgProbeEquivalences="
            + lcg.probeEquivalences
            + "\n%%%mzn-stat: lcgProbeExclusions="
            + lcg.probeExclusions
            + "\n%%%mzn-stat: lcgProbePasses="
            + lcg.probePasses
            + "\n%%%mzn-stat: lcgProbeTime="
            + lcg.probeNanos / 1e9
            + "\n%%%mzn-stat: lcgProbeExhausted="
            + lcg.probeExhausted
            + "\n%%%mzn-stat: lcgProbeBarren="
            + lcg.probeBarren
            + "\n");
  }

  /**
   * Solves the root refutation of a satisfaction model now when nothing woke it at the root (no
   * domain changed), before JaSAT alone solves a CNF of the model, which does not run it: hole-10
   * of XCSP 2017 (the pigeon-hole as conflict tables) is refuted here in a few pivots, and
   * SocialGolfers-08-04-11 of XCSP 2024 in half a second, while JaSAT does not finish either.
   *
   * @return false when the refutation proved the model unsatisfiable
   */
  private boolean refuteAtRoot() {
    if (refutation != null && !refutation.solved()) {
      try {
        refutation.consistency(store);
      } catch (FailException e) {
        lcgStatus = CdclSolver.UNSAT;
        return false;
      }
    }
    return true;
  }

  /**
   * The LCG solver alone ({@link RucopTrace#LCG_PLAIN}), without what {@link #executeLcgSearch}
   * adds to it (hints, probes, searches before it, LNS, cores): the clauses of the model and its
   * search annotation, solved or minimised, and the counters of the solver.
   */
  private boolean executePlainLcg(Var costVar) {
    lcg = new LcgSolver(store);
    lcg.setSeed(options.getRandomSeed());
    for (IntVar[][] clause : sat.collectedClauses()) {
      lcg.addClause(clause[0], clause[1]);
    }
    lcg.setAnnotation(annotationSelect(annotatedSearch), false);
    lcg.onSolution(this::printSolution);
    if (RucopTrace.LCG_CONFLICTS != Long.MAX_VALUE) {
      lcg.sat().setConflictLimit(RucopTrace.LCG_CONFLICTS);
    }
    lcgStatus = costVar == null ? lcg.solve() : lcg.minimize((IntVar) costVar);
    LcgReport.plain(lcg, lcgStatus);
    return numberSolutions > 0;
  }

  /**
   * Solves with lazy clause generation: JaSAT searches, the store's constraints propagate and
   * explain their prunings. Solutions are printed when found, with the domains fixed to them.
   */
  private boolean executeLcgSearch(Var costVar) {
    if (RucopTrace.LCG_PLAIN) {
      return executePlainLcg(costVar);
    }
    Portfolio.Worker worker = options.portfolioWorker();
    ClausalModel clausal = dictionary.clausalModel;
    dictionary.clausalModel = null;
    if (clausal != null
        && costVar == null
        && worker == null
        && options.proof() == null
        && !options.getAll()
        && options.getNumberSolutions() <= 1
        && options.freeSearch()) {
      if (!refuteAtRoot()) {
        return false;
      }
      if (executeClausalSearch(clausal)) {
        return numberSolutions > 0;
      }
    }
    if (PureClauseModel.enabled()
        && costVar == null
        && worker == null
        && options.proof() == null
        && !options.getAll()
        && options.getNumberSolutions() <= 1
        && options.freeSearch()) {
      // under free search (-f, or a model without search annotation, unless --default-search
      // input), a model of clauses alone is a CNF that JaSAT solves on its own; a fixed search
      // stays with LCG, which follows it
      Set<Constraint> ignored = Collections.newSetFromMap(new IdentityHashMap<>());
      if (linearRelaxation != null) {
        ignored.add(linearRelaxation);
      }
      if (refutation != null) {
        ignored.add(refutation);
      }
      ignored.addAll(dictionary.windowSequences);
      if (!refuteAtRoot()) {
        return false;
      }
      PureClauseModel cnf =
          PureClauseModel.of(
              store, sat.collectedClauses(), ignored, dictionary.lexPairs, this::declaredVariables);
      if (cnf != null) {
        return executePureClauseSearch(cnf);
      }
    }
    // the hint and bound of a free search probe that did not finish (see freeLpProbe)
    IntVar[] probeVars = null;
    int[] probeValues = null;
    if (lpProbing && options.freeSearch() && !enumerating(costVar)) {
      int probed = freeLpProbe(costVar);
      if (probed != CdclSolver.UNKNOWN) {
        lcgStatus = probed;
        return numberSolutions > 0;
      }
      if (lcgHint != null) {
        probeVars = lcgHinted;
        probeValues = lcgHint;
        lcgHinted = null;
        lcgHint = null;
      }
    }
    // a solution of the probe bounds the search
    boolean probed = probeValues != null && costVar instanceof IntVar;
    int probeCost = lcgLastCost;
    // local search runs on the store before the solver takes it over
    LocalSearch ls = null;
    // -a on an optimisation problem prints every better solution, local search included
    boolean enumerate = enumerating(costVar);
    if (options.freeSearch() && !enumerate) {
      DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
      searchVars.defaultVars();
      ls = runLocalSearch(costVar, searchVars, worker, true);
    }
    // the pump dives in the store, before the solver takes it over
    Hint pumped = options.freeSearch() && ls == null ? pumpHint() : null;
    // the dive that fills the slots of a fixed multiset, largest value first
    Hint dived = options.freeSearch() && ls == null ? slotDive(costVar) : null;
    // a packing of a bin packing into the lower bound of the bins it minimizes
    Hint completed = options.freeSearch() && ls == null ? binCompletionHint(costVar) : null;
    // a project schedule of the cumulative resources, before the solver takes the store over
    Hint scheduled =
        options.freeSearch() && ls == null && costVar instanceof IntVar c
            ? projectScheduleHint(c, worker)
            : null;
    if (scheduled == null && completed != null) {
      // the packing, printed already, is the first solution of the solver as a schedule is
      scheduled = completed;
    }
    if (scheduled == null
        && (options.freeSearch() || defaultSearch)
        && ls == null
        && costVar instanceof IntVar c) {
      // a MaxSAT model: the best assignment of MaxSAT local search, also for model search when
      // the model has no search annotation to follow
      scheduled = maxSatHint(c, worker);
    }
    if (scheduled == null && options.freeSearch() && ls == null && costVar instanceof IntVar c) {
      // a cost that is a function of a few decision variables: their tabu search
      scheduled = functionalHint(c, worker);
      tabuHint = scheduled;
    }
    if (options.timeOutPassed()) {
      // the probes and hints above took the time: setting up the solver for a search that stops at
      // once took seconds more on large models (the clauses of its graphs, LNS, the core-guided
      // phase); the run ends as a time-out with the solutions found so far
      label.timeOutOccured = true;
      return numberSolutions > 0;
    }
    lcg = new LcgSolver(store);
    lcg.setSeed(options.getRandomSeed());
    lcg.setUnusedVariables(lcgUnusedVariables());
    // an integer variable that became an alias of a Boolean is in no constraint, unless it is an
    // output, whose equality with the Boolean is posted
    lcg.setUnusedVariables(
        dictionary.binaryEqAliases.stream().filter(x -> x.dom().sizeConstraints() == 0).toList());
    lcg.setUnusedVariables(unconstrainedAliases());
    if (options.proof() != null) {
      try {
        lcg.setProof(
            new FileOutputStream(options.proof() + ".opb"),
            new FileOutputStream(options.proof() + ".pbp"));
        if (dictionary.rootTrail != null) {
          lcg.setRootTrail(dictionary.rootTrail);
          dictionary.rootTrail = null;
        }
      } catch (FileNotFoundException e) {
        throw new UncheckedIOException(e);
      }
    }
    lcg.setRestartPresolve(options.presolveRestart());
    if (enumerate && !lcg.setEnumeration(enumeratedVariables())) {
      throw new IllegalStateException("the output variables cannot be enumerated by LCG");
    }
    // the blocking clauses over the printed variables print each output once
    printsDistinct = enumerate;
    // the hints of constraints first; a solution of local search replaces them
    Hint constraintHint = constraintHints();
    if (constraintHint != null) {
      lcg.setPhase(constraintHint.vars, constraintHint.values);
    }
    if (pumped != null) {
      lcg.setPhase(pumped.vars, pumped.values);
    }
    if (dived != null) {
      lcg.setPhase(dived.vars, dived.values);
    }
    DecompositionBound.Primal columns =
        decomposition == null || !options.freeSearch() ? null : decomposition.primal();
    if (columns != null && !columns.feasible()) {
      lcg.setPhase(columns.vars(), columns.values());
    }
    if (ls != null) {
      IntVar[] hinted = hintedVariables();
      int[] hintValues = ls.getSolution(hinted);
      if (hintValues != null) {
        lcg.setPhase(hinted, hintValues);
      }
      if (costVar == null) {
        // the solution of local search, printed already, is the answer
        lcgStatus = CdclSolver.SAT;
        return true;
      }
      // local search may end on a solution worse than the best one it printed (j3033_2: 682
      // after 493), which is the incumbent's cost, of the objective statistic and of the bound
      int lsCost = Math.min(ls.getCostValue(), bestPrintedCost.get());
      lcgLastCost = lsCost;
      lcg.setSharedBound(() -> worker == null ? lsCost : Math.min(lsCost, worker.sharedBound()));
    } else if (freeFirstValues != null && (scheduled == null || freeFirstCost <= scheduledCost)) {
      // the best solution of free search without learning, which ran first
      lcg.setIncumbent(freeFirstVars, freeFirstValues);
      // the annotation's slice after it may have printed a better solution
      lcgLastCost = Math.min(freeFirstCost, bestPrintedCost.get());
    } else if (scheduled != null) {
      // the schedule is the solver's first solution: branch and bound and neighbourhood search
      // go on from it (as a bound and phase alone, neighbourhood search never ran: j60_45_1)
      lcg.setIncumbent(scheduled.vars, scheduled.values);
      lcgLastCost = Math.min(scheduledCost, bestPrintedCost.get());
      if (scheduled == tabuHint) {
        // the tabu search's cost also as a bound from the start: with the incumbent alone, the
        // proof of low autocorrelation n = 20 took 100 s instead of 5 s
        int tabuCost = scheduledCost;
        lcg.setSharedBound(
            () -> worker == null ? tabuCost : Math.min(tabuCost, worker.sharedBound()));
      } else if (worker != null) {
        lcg.setSharedBound(worker::sharedBound);
      }
    } else if (fixedFirstCost != Integer.MAX_VALUE && !probed) {
      // the best solution of the annotation's search without learning, which ran first
      int firstCost = fixedFirstCost;
      lcgLastCost = firstCost;
      // no bound: LCG searches as without the first search, and prints only better solutions; with
      // the bound from the start its search changed (lot-sizing pigment20a 82 s to 163 s, and
      // city-5-06 not proved in 240 s, against 152-171 s without it)
      if ("1".equals(options.freeConfig("fixed-first-bound", "0"))) {
        lcg.setSharedBound(() -> firstCost);
      }
    } else if (probed) {
      lcgLastCost = probeCost;
      lcg.setSharedBound(
          () -> worker == null ? probeCost : Math.min(probeCost, worker.sharedBound()));
    } else if (worker != null && costVar != null) {
      lcg.setSharedBound(worker::sharedBound);
    }
    if (probeVars != null) {
      lcg.setPhase(probeVars, probeValues);
    }
    if (worker != null
        && costVar != null
        && !"0".equals(options.freeConfig("lcg-shared-phase", "1"))) {
      lcg.setSharedPhase(worker.sharedSolution(dictionary::getVariable));
    }
    if (columns != null && columns.feasible()) {
      // an integer solution of the restricted master of the decomposition bound
      lcg.setPhase(columns.vars(), columns.values());
    }
    if (worker != null) {
      worker.onStop(lcg::stop);
      shareClauses(worker);
    }
    for (IntVar[][] clause : sat.collectedClauses()) {
      lcg.addClause(clause[0], clause[1]);
    }
    if ((ls != null
            || scheduled != null
            || probed
            || freeFirstValues != null
            || fixedFirstCost != Integer.MAX_VALUE)
        && costVar instanceof IntVar cost) {
      // the solution of local search was printed already; the core-guided phase, which ignores
      // the bound, or the first descent, before the bound is taken, can find one no better. The
      // incumbent may be the hint of local search or of the probe, worse than the best solution
      // free search without learning printed before them: it printed 10 again after 10
      lcg.onSolution(
          slowUnsolvedRace(
              () -> {
                fixedFirstLcgBest = Math.min(fixedFirstLcgBest, cost.value());
                if (cost.value() < Math.min(lcgLastCost, bestPrintedCost.get())) {
                  printSolution();
                }
              }));
    } else {
      lcg.onSolution(slowUnsolvedRace(this::printSolution));
    }
    if (costVar instanceof IntVar) {
      LcgSolver solver = lcg;
      lcg.onBound(
          lower -> {
            lcgBoundRaised = solver.sat().now();
            synchronized (lcgBounds) {
              lcgBounds.addLast(new long[] {lcgBoundRaised, lower});
            }
            if (reportBound(lower)) {
              solver.stop();
            }
          });
    }
    boolean free = options.freeSearch();
    if (free && costVar == null && !LcgSolver.FULL_FIXPOINT_SET) {
      // satisfaction under free search returns to the clauses after each pruning: with the full
      // fixpoint (#317) nonogram non_fast_3 took 39 to 57 s instead of 4 to 6 s. Over 250
      // instances and two seeds (60 s), the satisfaction models that differed on both seeds all
      // did better without it (5 of 5), and the optimisation models with it (11 of 18)
      lcg.setFullFixpoint(false);
    }
    // under free search, runs that take turns at restarts: the annotation (or dom/wdeg without
    // one), the SAT solver's own decisions on literals with phase false, as in CP-SAT's default
    // search, and activity branching. The literals alone close the gap to CP-SAT on city-position
    // and gbac, but lose first solutions on scheduling models (cargo, linear-to-program, p1f) that
    // the other two find
    LcgSolver.Branching branching =
        LcgSolver.Branching.valueOf(
            options.freeConfig("lcg-branching", "alternate").toUpperCase(Locale.ROOT));
    boolean literalsOnly =
        branching == LcgSolver.Branching.LITERALS || branching == LcgSolver.Branching.AUTO;
    String interleave = options.freeConfig("interleave", literalsOnly ? "none" : "restart");
    // the assumptions of core-guided, neighbourhood and lower-bound runs on one decision level
    lcg.sat().setAssumptionsOnOneLevel(!"0".equals(options.freeConfig("lcg-assume-level", "1")));
    // runs of the annotation (or the default branching) backtrack one level after a conflict
    // instead of backjumping (see LcgSolver.setAnnotationChrono)
    lcg.setAnnotationChrono(Integer.parseInt(options.freeConfig("lcg-chrono", "10")));
    if (free) {
      lcg.setBranching(branching);
      if (branching != LcgSolver.Branching.ACTIVITY) {
        lcg.sat().setInitialPhase(false);
      }
      lcg.setKeepImprovingRun("1".equals(options.freeConfig("lcg-keep", "0")));
      // jumps of branch and bound a doubling step below the best solution (connect 2021: 465
      // solutions that each improved by 1 to 80, 19 s, with jumps 9 s; carpet-cutting 2.7 to 1.8
      // s);
      // off by default: on the wide set at 600 s the 35 instances where jumps fire take 1.6 % more
      // time in total (city-position city-7-04 265 to 401 s, peacable_queens 8 loses its proof)
      lcg.setJumps("1".equals(options.freeConfig("lcg-jumps", "0")));
      // once a solution is known, more literal runs per turn (CHANGELOG 320):
      // multi-agent-graph-coverage rnd_n10 proofs need half the conflicts with literals alone
      lcg.setLiteralRuns(
          Integer.parseInt(options.freeConfig("lcg-literal-runs", "1")),
          Integer.parseInt(options.freeConfig("lcg-literal-runs-solved", "6")));
      // no solution after 50,000 conflicts: the turns of the annotation give way to the literals
      // and activity branching (CHANGELOG 510). amaze2 2012-07-04, 06-29 and 03-08 found no
      // solution in 300 s on some seeds and are solved in 28 to 125 s; 28 instances where no
      // solution comes early, 240 s, two seeds: solved 25 -> 29, total time 8,486 -> 7,416 s.
      // Also for the default search of a satisfaction model without an annotation: 119 XCSP CSPs
      // that reach 30,000 conflicts or stay unsolved, 90 s, seeds 1 and 2, decided 223 -> 230,
      // total time 4,674 -> 4,298 s (AlmostMagic, ChainReaction, MagicSquare-sum, Primes and
      // PegSolitaireTable gain, Rostering-00-14-35 loses one run); jacop #942 had turned it off
      // there on single seeds of PegSolitaireTable-english-3-3-0 and SportsScheduling-dummy-14
      lcg.setAnnotationDrop(Long.parseLong(options.freeConfig("lcg-annotation-drop", "50000")));
      if (!LcgSolver.CHAIN_LIMIT_SET) {
        // short bound-literal chains (CHANGELOG 311): multi-agent-graph-coverage proofs about 2x
        // faster, two paired 600 s rounds 6/0 and 4/2 families better/worse with one more proof;
        // in the default search the changed learning lost on 5 families and won on none
        lcg.setChainLimit(Integer.parseInt(options.freeConfig("lcg-chain-limit", "64")));
      }
    }
    SelectChoicePoint<? extends Var> annotated =
        free && "none".equals(interleave) ? null : latticeFirst(annotationSelect(annotatedSearch));
    if (free && annotated == null && !"none".equals(interleave)) {
      annotated = lcgDefaultSelect(costVar);
    }
    if (free && annotated != null) {
      annotated = withObjectiveCosts(annotated);
    }
    if (!free
        && annotated != null
        && !"activity".equals(options.freeConfig("fixed-completion", "output"))) {
      // after the annotation, the output variables in input order, lower half first, as the
      // complementary search of fixed search without LCG
      DefaultSearchVars out = new DefaultSearchVars(dictionary);
      out.outputVars();
      List<IntVar> rest = new ArrayList<>();
      for (IntVar v : out.getIntVars()) {
        if (!v.singleton()) {
          rest.add(v);
        }
      }
      for (IntVar v : out.getBoolVars()) {
        if (!v.singleton()) {
          rest.add(v);
        }
      }
      if (RucopTrace.LCG_STATISTICS) {
        StringBuilder b = new StringBuilder("%% rucop_rest " + rest.size());
        for (IntVar v : rest) {
          b.append(' ').append(v.id());
        }
        RucopTrace.line(b.toString());
      }
      if (!rest.isEmpty()) {
        annotated =
            new SequenceSelect(
                List.of(
                    annotated,
                    new SplitSelect<>(rest.toArray(new IntVar[0]), null, new IndomainMiddle<>())));
      }
    }
    // decisions from the solution of the linear relaxation: on, off, or auto, on when the
    // simplex has value columns (LP-only 0/1 columns x = v), whose solution names the values: not
    // the columns of tried encodings that the root trial dropped (gbac UD8 342 instead of 89). On
    // concert-hall-cap 2024 200_20 the relaxation's solution is the optimum: -f proves it in 1 s
    // with them, 40-55 s without, and the model's annotation (offers rejected first) does not find
    // it in 60 s. Under -f also on when the relaxation has the subtour elimination cuts of trees,
    // whose root solution is often the optimum (surface-based-tsp berlin52: -f finds it in 2 s with
    // them, in 13-50 s without); in fixed search the activity runs it guides slowed berlin52 down
    // (149 s instead of 60 s). Under -f also on for a relaxation large by its rows, which is solved
    // at the root only (the store x warehouse MIP form of the 2026 warehouse olal41: 45,340 in
    // 240 s with it, 65,651 without the relaxation); not for one large by its columns only
    // (rcpsp-wet-diverse j60_19_6, 682 rows and 140,186 columns: no solution with it in 240 s),
    // nor for one with few columns (triangular 2015-2024, 36k-101k rows over 408-782 columns:
    // worse on 4 of 7 in 600 s with it, better on 2). Under -f also on for a set partitioning,
    // packing or covering relaxation (LinearRelaxation.setRows) of an optimisation problem, whose
    // root solution is almost integral: the crew schedules of XCSP 2025 BusScheduling c2 and r5a,
    // 199 rows over 14,773 columns, prove their optima 29 and 28 in 16-41 s with it; without it c2
    // is not proved in 600 s and r5a takes 306 s. The rows that linear overlap factoring rewrote
    // into rows over shared sums are no set rows in the relaxation, so the detector tells whether
    // the model's rows were (Tables.overlapSetRows): CSPLib bus driver scheduling r3 and r5 (160
    // and 199 rows over 19,091 and 7,292 shifts) then prove their optima 16 and 29 in 29 s and 28
    // s, unsolved in 240 s before
    String lpBranching = options.freeConfig("lcg-lp-branching", "auto");
    boolean lpGuided =
        linearRelaxation != null
            && ("on".equals(lpBranching)
                || "auto".equals(lpBranching) && lpGuidedByDefault(linearRelaxation, free));
    if (linearRelaxation != null && options.searchStatistics()) {
      FzConsole.println("%%%mzn-stat: lpGuided=" + lpGuided + "\n%%%mzn-stat-end");
    }
    if (free && lpGuided && annotated != null) {
      // the runs of the annotation follow the solution of the linear relaxation
      annotated = new LpGuidedSelect(linearRelaxation, annotated);
    }
    if (!free && lpGuided) {
      // fixed search: the runs of activity branching between the annotation's runs start from it
      lcg.setActivityGuide(new LpGuidedSelect(linearRelaxation, null, LP_GUIDE_ROOT));
    }
    // the hints of the constraints, or else the slots of the dive
    Hint firstHint = constraintHint != null ? constraintHint : dived;
    if (defaultSearch && firstHint != null) {
      // no search annotation: the runs of the default search start with the values of the hints
      IndomainLastSolution hinted = new IndomainLastSolution(firstHint.vars, new IndomainMin<>());
      hinted.hint(firstHint.vars, firstHint.values);
      SelectChoicePoint<IntVar> first = new SimpleSelect<>(firstHint.vars, null, hinted);
      annotated = annotated == null ? first : new SequenceSelect(List.of(first, annotated));
    }
    lcg.setAnnotation(annotated, free);
    if (presolve == null && !(enumerating(costVar) && NO_ENUMERATED_COMPLETION)) {
      // the annotation's runs take the assignment as a solution once the variables left are free;
      // the printed variables must be fixed (presolve rebuilds its removed variables from the
      // store's values, so not with it)
      List<Var> printed = new ArrayList<>(output.outputVariables);
      for (OutputArrayAnnotation a : output.outputArray) {
        printed.addAll(Arrays.asList(a.getArray()));
      }
      lcg.setCompletion(printed);
    }
    if (free && !"none".equals(System.getProperty("jacop.lcg.late", "defined"))) {
      // defined variables follow from the others: activity branches on them last. A defined 0/1
      // variable is the truth of a reified constraint, a literal CP-SAT's search branches on as on
      // any other: late, skill-allocation 5d_1, where all but 126 of 12,851 variables are defined
      // reifications, took no proof in 30 s instead of 5 s
      List<Var> late = new ArrayList<>();
      for (Var v : dictionary.definedVariables) {
        if (v instanceof IntVar x && (x.min() < 0 || x.max() > 1)) {
          late.add(v);
        }
      }
      if (costVar != null) {
        late.add(costVar);
      }
      lcg.setLateVariables(late);
    }
    if (!"none".equals(System.getProperty("jacop.lcg.late", "defined"))) {
      // the Booleans of redundant constraints, such as the arcs of a giant tour's Routes, follow
      // from the model's variables: branching on them first, as on the model's Booleans, took 53 s
      // instead of 0.9 s to the first solution of vrplc13_11_15_s3 with -f
      lcg.setLateVariables(dictionary.auxiliaryVariables);
    }
    if (free) {
      // turns: activity branching changes between the two orders at each restart. Each order wins
      // clearly on some models (smelt, java-routing and jobshop swv07 without, community-detection
      // dolphin and mario with), and no feature of the model tells which, neither the kinds of its
      // output and annotation variables nor the share of 0/1 variables. On mznbench (60 s,
      // lcg-split=0, two runs each) turns did better than Booleans first on 23 instances and worse
      // on 10 in both runs. Not the default: with lcg-split=40, the core-guided phase stalls on
      // celar graph05 without Booleans first (proved in 13 s with them, not in 60 s in turns).
      // The default, until-solution, takes those turns only until the first solution: Booleans
      // first found none in 600 s on the traveling tournament of XCSP 2024 with 24 to 40 teams,
      // whose whole home/away pattern it decides before any opponent
      String booleansFirst = options.freeConfig("lcg-booleans-first", "");
      switch (booleansFirst) {
        case "on" -> lcg.setBooleansFirst(true);
        case "off" -> lcg.setBooleansFirst(false);
        case "turns" -> lcg.setBooleansFirstTurns(true);
        case "", "until-solution" ->
            lcg.setBooleansFirstTurnsUntilSolution(
                true, Long.parseLong(options.freeConfig("lcg-booleans-first-after", "2000")));
        default -> throw new IllegalArgumentException("lcg-booleans-first=" + booleansFirst);
      }
      // objective lower-bound search: conflicts of its runs per conflict of branch and bound
      lcg.setLowerBoundSearch(Double.parseDouble(options.freeConfig("lcg-lb", "0.5")), 1000);
      // objective shaving in those runs: each assumes the objective a growing step above its bound
      lcg.setShaving("on".equals(options.freeConfig("lcg-shave", "on")));
      lcg.setLowerBoundGrowth(Double.parseDouble(options.freeConfig("lcg-lb-growth", "1")));
      // dichotomic bound search in place of the core-guided phase, for a portfolio thread on the
      // lower bound, until the relative gap is within this share of the best solution
      lcg.setBisection(Double.parseDouble(options.freeConfig("lcg-bisect", "0")));
      // core-guided search for a sum objective before branch and bound: its share of the time,
      // and the conflicts one call of the solver may take before it stops. With cost variables
      // first, branch and bound finds near-optimal solutions at once and needs the time more:
      // jp-encoding data300 is proved in 1.7 s with a share of 0.1, in 25 s with 0.5.
      boolean costsFirst = objectiveCosts != null && objectiveCosts.length > 0;
      // after the tabu search of a functional model, branch and bound goes on from its solution:
      // the core-guided phase left low autocorrelation n = 22 unproved in 240 s (156 s without)
      String coreShare = tabuHint != null ? "0" : costsFirst ? "0.1" : "0.5";
      lcg.setCoreSearch(
          Double.parseDouble(options.freeConfig("lcg-core", coreShare)),
          100_000,
          Long.parseLong(options.freeConfig("lcg-core-call", "5000")));
      // a short core-guided probe, then branch and bound for a share of the time, then the rest
      // of the core-guided phase: easy models need no core-guided phase
      lcg.setCoreDelay(
          Double.parseDouble(options.freeConfig("lcg-core-delay", "0.05")),
          10_000,
          Double.parseDouble(options.freeConfig("lcg-core-probe", "0.02")));
    }
    AdaptiveLns lns = free ? lnsNeighbourhoods(costVar) : null;
    addScheduleProposer(lns);
    addMaxSatProposer(lns);
    addFunctionalProposer(lns);
    if (lns != null) {
      // propagating the store between solver calls would pass the solver's view of the root
      lns.disable(AdaptiveLns.Kind.PROPAGATION);
      if (columns != null && "1".equals(options.freeConfig("lns-blocks", "1"))) {
        // the blocks of the decomposition bound, those far from integral in its master first
        lns.addGroups(columns.blocks(), columns.fractionality());
      }
      lcg.setLns(
          lns,
          Double.parseDouble(options.freeConfig("lns-share", "3")),
          Long.parseLong(options.freeConfig("lns-conflicts", "200")));
      // the runs pause once the best solution stops improving: then it is often optimal, and the
      // time goes to the proof
      lcg.setLnsStall(
          Double.parseDouble(options.freeConfig("lns-stall", "2")),
          Long.parseLong(options.freeConfig("lns-stall-min", "30000")));
    }
    if (!free && annotated != null) {
      // restarts under the annotation: off (followed down each branch, as without learning),
      // replay (each run follows it again, with the learnt clauses), alternate or turns (runs take
      // turns with activity branching and the SAT solver's decisions); fixed-restarts-from=solution
      // restarts only after a first solution. Off is the default: the fixed search (fd) category of
      // the MiniZinc Challenge requires the search of the annotation, and the runs of alternate
      // and turns branch on other variables and values (turns solves nonogram 2026 hard_02 in
      // 15 s, off not in 120 s)
      String restarts = options.freeConfig("fixed-restarts", "off");
      String from = options.freeConfig("fixed-restarts-from", "start");
      if (!"start".equals(from) && !"solution".equals(from)) {
        throw new IllegalArgumentException("fixed-restarts-from=" + from);
      }
      lcg.setFixedRestarts(
          LcgSolver.FixedRestarts.valueOf(restarts.toUpperCase(Locale.ROOT)),
          "solution".equals(from));
      // the core-guided phase of free search, but only when the annotation has no solution after
      // fixed-core-delay of the time: unit-commitment L12 has none under its annotation in 60 s,
      // while the cores' assumptions find one in seconds. With a solution the annotation keeps the
      // time: core-guided search from the start lost the proofs of city-position and triangular.
      // Off by default: the assumptions of the core-guided phase are not the annotation's search
      double fixedCore = Double.parseDouble(options.freeConfig("fixed-core", "0"));
      if (fixedCore > 0) {
        lcg.setCoreSearch(
            fixedCore, 100_000, Long.parseLong(options.freeConfig("lcg-core-call", "5000")));
        lcg.setCoreDelay(
            Double.parseDouble(options.freeConfig("fixed-core-delay", "0.15")), 10_000, 0);
        lcg.setCoresWithoutSolutionOnly(true);
      }
    }
    if (RucopTrace.LCG_STATISTICS && RucopTrace.LCG_CONFLICTS != Long.MAX_VALUE) {
      lcg.sat().setConflictLimit(RucopTrace.LCG_CONFLICTS);
    }
    if (options.getTimeOut() > 0 && CdclSolver.VIRTUAL_CLOCK) {
      // the virtual clock counts the search's work only: the whole time-out goes to the search
      lcg.sat().setDeadline(lcg.sat().now() + options.getTimeOut() * 1_000_000L);
    } else if (options.getTimeOut() > 0) {
      // the time-out covers the whole run: reading and setting up the model took part of it
      lcg.sat().setDeadline(System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
    }
    // the core-guided phase and the branch and bound before it take shares of the limit as work,
    // not as time, so that a run repeats whatever the load of the machine; without -t, shares of a
    // minute's work, as with -t 60000
    lcg.setTimeLimit(
        options.getTimeOut() > 0
            ? options.getTimeOut()
            : Long.parseLong(options.freeConfig("lcg-core-time", "60000")));
    if (earlyProber != null) {
      printProbeStatistics(earlyProber);
      earlyProber = null;
      if (probeRefuted) {
        lcgStatus = CdclSolver.UNSAT;
        return false;
      }
      if (lcgProbeOnly) {
        lcgStatus = CdclSolver.UNKNOWN;
        return false;
      }
    } else if (lcgProbe > 0 && lcgProbeDelay > 0) {
      long limit = options.getTimeOut() > 0 ? options.getTimeOut() : 60_000L;
      lcg.setDelayedProbe(
          lcg.sat().now() + (long) (lcgProbeDelay * limit * 1_000_000L),
          (long) (lcgProbe * limit * 1_000_000L));
    } else if (lcgProbe > 0) {
      // root probing of the 0/1 variables: facts only, the model stays as it is
      if (!"none".equals(lcgProbeLp)) {
        lcg.keepProbeConflicts(Integer.getInteger("jacop.lcg.probe.conflicts", 100_000));
      }
      boolean feasible = lcg.probeRoot(probeBudget(probeTimeLeft()));
      printProbeStatistics(lcg);
      if (feasible && lcgProbeOnly && !"none".equals(lcgProbeLp)) {
        probedRootBound();
      }
      if (!feasible) {
        lcgStatus = CdclSolver.UNSAT;
        return false;
      }
      if (lcgProbeOnly) {
        lcgStatus = CdclSolver.UNKNOWN;
        return false;
      }
    }
    // fixed search gives way only without a solution, to the annotation's search without learning
    // the search without learning that LCG gives way to would print the solutions found again;
    // under --proof LCG keeps the search: its proof is closed when its search returns, and a second
    // search after a slice without learning wrote its steps to the closed proof
    Thread slowCheck =
        worker == null && (free || fixedLabel != null) && !enumerate && options.proof() == null
            ? slowLcgCheck(costVar, !free)
            : null;
    // under -f LCG keeps the search after the annotation's search: it gave way on 4 of the 115
    // models of the wide set where that search runs, and at 600 s the search without learning
    // proved 1 of them, LCG 3 (crosswords grid-05.04_dict-80 in 315 s, generalized peaceable queens
    // n9_q5 in 170 s)
    Thread firstCheck = null;
    if (fixedFirstMillis > 0 && free) {
      fixedFirstOutcome = 2;
    } else if (fixedFirstMillis > 0) {
      firstCheck = fixedFirstCheck(lcg);
    }
    if (lpProbing) {
      linearRelaxation.rememberSearchStart();
      lcg.atRootAfter(lpProbeMs * 1_000_000L, this::resumeRelaxation);
    }
    try {
      lcgStatus = costVar == null ? lcg.solve() : lcg.minimize((IntVar) costVar);
    } finally {
      // -n or --gap stops the search by throwing from the solution listener: the checks would go on
      // after the run, printing and keeping the solver
      if (slowCheck != null) {
        slowCheck.interrupt();
      }
      if (firstCheck != null) {
        firstCheck.interrupt();
      }
    }
    if (RucopTrace.LCG_STATISTICS) {
      LcgReport.phase("main", lcg, lcgStatus, lcgSlow, fixedTasteDue);
    }
    if (lpProbing) {
      // the probe finished the search: the relaxation was never solved
      linearRelaxation.suspend(false);
      lpProbing = false;
      lpProbeFinished = true;
    }
    if (lcgProbe > 0 && lcgProbeDelay > 0 && lcg.probePasses > 0) {
      printProbeStatistics(lcg);
    }
    if (firstCheck != null) {
      firstCheck = null;
    }
    if (slowCheck != null) {
      // a finished virtual thread keeps its task, and the task the solver: free search without
      // learning, which runs in this frame, would keep the solver and its clauses
      slowCheck = null;
    }
    if (fixedTasteDue && lcgStatus == CdclSolver.UNKNOWN && !tooLateForFreeSearch(lcg)) {
      return tasteFixedWithoutLearning(costVar);
    }
    if (lcgSliceDue && lcgStatus == CdclSolver.UNKNOWN && !tooLateForFreeSearch(lcg)) {
      return alternateWithoutLearning();
    }
    if (lcgCopSliceDue
        && lcgStatus == CdclSolver.UNKNOWN
        && costVar instanceof IntVar cost
        && !tooLateForFreeSearch(lcg)) {
      return alternateOptimisationWithoutLearning(cost);
    }
    if (lcgSlow
        && lcgSlowUnsolved
        && !lcgHopeless
        && free
        && costVar != null
        && lcgStatus == CdclSolver.UNKNOWN
        && !tooLateForFreeSearch(lcg)
        && Double.parseDouble(options.freeConfig("lcg-unsolved-cp-share", "1")) > 0) {
      return alternateUnsolved(costVar);
    }
    if (lcgSlow && lcgStatus == CdclSolver.UNKNOWN && !tooLateForFreeSearch(lcg)) {
      if (free) {
        return continueWithoutLcg(costVar);
      }
      // the check stops LCG only without a solution, but LCG can print one between the check and
      // the stop: the search without learning then finds no better one, which is no refutation
      boolean found = continueFixedWithoutLcg(costVar);
      return found || numberSolutions > 0;
    }
    return numberSolutions > 0;
  }

  // test hook: the speed check of LCG free search stops LCG as slow without a solution just as LCG
  // prints its first one, a race between the check's thread and the search otherwise
  static volatile boolean slowUnsolvedRaceForTest;

  private Runnable slowUnsolvedRace(Runnable listener) {
    if (!slowUnsolvedRaceForTest) {
      return listener;
    }
    return () -> {
      boolean first = !solutionFound;
      listener.run();
      if (first && solutionFound && !lcgSlow) {
        lcgSlowUnsolved = true;
        lcgSlow = true;
        lcg.stop();
      }
    };
  }

  // whether free search runs after slow LCG gave way without a solution, for good or in slices
  private boolean afterSlowLcg() {
    return slowLcg != null || unsolvedSlicing;
  }

  // the slices of search without learning that LCG free search without a solution alternated with
  private int lcgUnsolvedSlices;
  // set while the slices of alternateUnsolved run: free search is built as after slow LCG gave way
  private boolean unsolvedSlicing;

  /**
   * Alternates free search without learning with LCG on an optimisation model after slow LCG free
   * search gave way without a solution ({@link #slowLcgCheck}), until one of them finds a first
   * solution; that one keeps the rest of the time. Search without learning gets
   * lcg-unsolved-cp-share (1) times the time LCG had, then LCG goes on with its learnt clauses for
   * twice its time before, and both shares double. Before, LCG gave way for good: on code-generator
   * (MiniZinc Challenge 2020) LCG makes 5 to 20 conflicts a second and finds its first solution
   * after 60 to 180 s, while search without learning, free or under the annotation, finds none in
   * 240 s, so at 1200 s mips_pgp.crypto.encryptfile and mips_gcc.real.eiremain ended without a
   * solution. On ihtc-2024-marte i14, for which the hand-over was made, search without learning
   * finds its first solution in under 30 s, inside its first slice. Each slice of search without
   * learning runs in a store level of its own, with the constraints and clauses that only the LCG
   * solver held posted there ({@link LcgSolver#lend}), as in {@link #alternateWithoutLearning}.
   *
   * @param costVar the cost variable
   * @return whether a solution was found
   */
  private boolean alternateUnsolved(Var costVar) {
    CdclSolver cdcl = lcg.sat();
    long end = cdcl.deadline();
    if (numberSolutions > 0) {
      // LCG printed its first solution between the speed check and its stop, which takes effect at
      // its next decision: LCG found the first solution, so it keeps the rest of the time. The
      // first slice of search without learning took that solution for its own and ended the
      // search with it, at a fraction of the time limit
      if (runUnsolvedLcgSlice((IntVar) costVar, Math.max(1, end - cdcl.now()), end)
          && lcgStatus != CdclSolver.UNKNOWN) {
        // no better solution than the best printed one: it is optimal
        lcgStatus = CdclSolver.SAT;
      }
      return true;
    }
    long lcgShare = Math.max(1, cdcl.now() - lcgStart);
    double cpShare = Double.parseDouble(options.freeConfig("lcg-unsolved-cp-share", "1"));
    long cpMillis = Math.max(1, (long) (cpShare * lcgShare / 1_000_000L));
    FreeSearch sliceSearch = buildUnsolvedSliceSearch(costVar);
    while (true) {
      lcgUnsolvedSlices++;
      reportUnsolvedSlice(cdcl.conflicts, cpMillis);
      runUnsolvedCpSlice(sliceSearch, cpMillis, Math.max(1, (end - cdcl.now()) / 1_000_000L));
      if (unsolvedCpSliceDecided()) {
        return numberSolutions > 0;
      }
      if (options.getTimeOut() > 0 && options.getRemainingTimeOut() <= 0 || cdcl.now() >= end) {
        return false;
      }
      lcgShare *= 2;
      cpMillis *= 2;
      if (runUnsolvedLcgSlice((IntVar) costVar, lcgShare, end)) {
        return numberSolutions > 0;
      }
    }
  }

  // the free search the slices of alternateUnsolved resume, built as after slow LCG gave way
  private FreeSearch buildUnsolvedSliceSearch(Var costVar) {
    unsolvedSlicing = true;
    freeSearchBuildOnly = true;
    try {
      executeFreeSearch(costVar);
    } finally {
      freeSearchBuildOnly = false;
      unsolvedSlicing = false;
    }
    return freeSearch;
  }

  private void reportUnsolvedSlice(long conflicts, long cpMillis) {
    if (options.searchStatistics() || RucopTrace.LCG_STATISTICS) {
      IO.println(
          "%%%mzn-stat: lcgUnsolvedSlice=" + lcgUnsolvedSlices + "," + conflicts + "," + cpMillis);
    }
    if (options.debug()) {
      IO.println(
          "%% LCG without a solution after "
              + conflicts
              + " conflicts: free search without learning for "
              + cpMillis
              + " ms");
    }
  }

  /**
   * The wall-clock deadline of a slice of free search without learning that runs for the given
   * time. Under the virtual clock the slice ends on its time limit alone, counted in propagations,
   * as the main free search does: a wall-clock deadline of the slice's own length fired first when
   * propagation ran slower than the virtual rate, or the machine was loaded, so that runs with the
   * same flags took different slices. The watchdog still stops a run that hangs.
   *
   * @param millis the time of the slice, in milliseconds
   * @return the deadline as given by {@link System#currentTimeMillis()}, or 0 for none
   */
  private long sliceDeadline(long millis) {
    if (FreeSearch.VIRTUAL_CLOCK) {
      return 0;
    }
    return System.currentTimeMillis() + Math.min(millis, options.getRemainingTimeOut());
  }

  /**
   * Runs one slice of free search without learning for alternateUnsolved, in a store level of its
   * own lent by the LCG solver; when it finds the first solution it keeps the rest of the time.
   *
   * @param sliceSearch the free search of the slices
   * @param cpMillis the time of the slice
   * @param virtualLeft the time LCG has left, for the virtual clock
   */
  private void runUnsolvedCpSlice(FreeSearch sliceSearch, long cpMillis, long virtualLeft) {
    int root = store.level;
    store.setLevel(root + 1);
    Runnable giveBack = lcg.lend();
    try {
      for (IntVar[][] clause : this.sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      freeSearchStatus =
          sliceSearch.resume(sliceDeadline(cpMillis), FreeSearch.VIRTUAL_CLOCK ? cpMillis : 0);
      long left = options.getRemainingTimeOut();
      if (numberSolutions > 0 && freeSearchStatus == FreeSearch.Status.SATISFIED && left > 0) {
        // search without learning found the first solution: it keeps the rest of the time, as
        // when LCG gave way for good
        freeSearchStatus =
            sliceSearch.resume(sliceDeadline(left), FreeSearch.VIRTUAL_CLOCK ? virtualLeft : 0);
      }
    } finally {
      store.removeLevel(root + 1);
      store.setLevel(root);
      giveBack.run();
    }
  }

  // whether the slice of free search without learning ended the search: it found a solution, or
  // explored the whole tree
  private boolean unsolvedCpSliceDecided() {
    boolean exhausted =
        freeSearchStatus == FreeSearch.Status.UNSATISFIABLE
            || freeSearchStatus == FreeSearch.Status.OPTIMAL;
    if (exhausted) {
      lcgStatus = numberSolutions > 0 ? CdclSolver.SAT : CdclSolver.UNSAT;
    }
    return exhausted || numberSolutions > 0;
  }

  /**
   * Lets LCG go on with its learnt clauses for its share of the time; at the end of it, LCG gives
   * way again unless it found a solution, and then it keeps the rest of the time.
   *
   * @param cost the cost variable
   * @param lcgShare the share of LCG, in nanoseconds of its clock
   * @param end the deadline of LCG
   * @return true if the search is over: decided, solved or out of time
   */
  private boolean runUnsolvedLcgSlice(IntVar cost, long lcgShare, long end) {
    CdclSolver cdcl = lcg.sat();
    lcg.unstop();
    cdcl.setAlarm(
        cdcl.now() + lcgShare,
        () -> {
          if (!solutionFound) {
            lcg.stop();
          }
        });
    lcgStatus = lcg.minimize(cost);
    cdcl.setAlarm(Long.MAX_VALUE, null);
    return lcgStatus != CdclSolver.UNKNOWN || numberSolutions > 0 || cdcl.now() >= end;
  }

  // set when the satisfaction probe stopped LCG for a slice of search without learning
  private volatile boolean lcgSliceDue;
  // the slices of search without learning that a satisfaction search alternated with LCG
  private int lcgSatSlices;
  // the time of a slice of search without learning as a share of LCG's time before it
  private double lcgSliceShare = 1;

  /**
   * Alternates search without learning with LCG on a satisfaction model, after the probe found that
   * learning cuts little ({@link #learningCutsLittle}) or that LCG makes few conflicts a second.
   * Free search without learning gets three times the time LCG had before the probe stopped it
   * after weak learning (lcg-sat-cp-share), as much after slow learning (lcg-sat-slow-share), then
   * LCG goes on with its learnt clauses for twice its first share, and both shares double until one
   * of them decides the model or the time is up. Each slice goes on with the same free search, its
   * restarts, weights and saved phases. Before, the probe handed the model over for good: XCSP 2022
   * BlockedQueens-48-1721237620 and BlockedQueens-50-1642399343, which LCG proves unsatisfiable in
   * 312 and 93 s, stayed open at 600 s without learning. Each slice of search without learning runs
   * in a store level of its own, with the constraints and clauses that only the LCG solver held
   * posted there ({@link LcgSolver#lend}); removing the level gives the store back to LCG as it
   * left it.
   *
   * @return whether a solution was found
   */
  private boolean alternateWithoutLearning() {
    lcgSliceDue = false;
    CdclSolver sat = lcg.sat();
    long end = sat.deadline();
    long lcgShare = Math.max(1, sat.now() - lcgStart);
    long cpMillis = Math.max(1, (long) (lcgSliceShare * lcgShare / 1_000_000L));
    // the search is built at the root, below the levels of the slices: the time stamps of its
    // branchings (input order of the annotation) live at the level they were made at
    freeSearchBuildOnly = true;
    try {
      executeFreeSearch(null);
    } finally {
      freeSearchBuildOnly = false;
    }
    FreeSearch sliceSearch = freeSearch;
    while (true) {
      lcgSatSlices++;
      if (options.debug()) {
        IO.println(
            "%% LCG stopped after "
                + sat.conflicts
                + " conflicts; "
                + cpMillis
                + " ms of free search without learning");
      }
      int root = store.level;
      store.setLevel(root + 1);
      Runnable giveBack = lcg.lend();
      try {
        for (IntVar[][] clause : this.sat.collectedClauses()) {
          store.impose(new BoolClause(clause[0], clause[1]));
        }
        // every slice goes on with the same search: its restarts, dom/wdeg weights and saved phases
        freeSearchStatus =
            sliceSearch.resume(sliceDeadline(cpMillis), FreeSearch.VIRTUAL_CLOCK ? cpMillis : 0);
      } finally {
        store.removeLevel(root + 1);
        store.setLevel(root);
        giveBack.run();
      }
      if (freeSearchStatus == FreeSearch.Status.UNSATISFIABLE) {
        lcgStatus = CdclSolver.UNSAT;
        return false;
      }
      if (numberSolutions > 0) {
        lcgStatus = CdclSolver.SAT;
        return true;
      }
      if (options.getTimeOut() > 0 && options.getRemainingTimeOut() <= 0) {
        return false;
      }
      lcgShare *= 2;
      cpMillis *= 2;
      sat.setDeadline(end - sat.now() > lcgShare ? sat.now() + lcgShare : end);
      try {
        lcgStatus = lcg.solve();
      } finally {
        sat.setDeadline(end);
      }
      if (lcgStatus != CdclSolver.UNKNOWN || sat.now() >= end) {
        return numberSolutions > 0;
      }
    }
  }

  /**
   * Solves a model of clauses alone with JaSAT, as CdclMain solves its CNF (see {@link
   * PureClauseModel}), and prints the solution with the store's variables fixed to it.
   */
  private boolean executePureClauseSearch(PureClauseModel cnf) {
    pureSat = cnf.solver;
    pureShaped = cnf.shapedConstraints;
    pureLexPairs = cnf.lexPairs;
    pureCardinalities = cnf.cardinalityRows;
    pureComplementFixed = cnf.complementFixed != 0;
    if (options.debug()) {
      FzConsole.println("% pure clause model: " + cnf.numVars() + " variables solved by JaSAT");
    }
    if (options.getTimeOut() > 0 && CdclSolver.VIRTUAL_CLOCK) {
      pureSat.setDeadline(pureSat.now() + options.getTimeOut() * 1_000_000L);
    } else if (options.getTimeOut() > 0) {
      pureSat.setDeadline(System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
    }
    String dump = System.getProperty("org.jacop.fz.pureClauses.dump");
    if (dump != null) {
      try (java.io.Writer w = Files.newBufferedWriter(Path.of(dump))) {
        pureSat.writeDimacs(w);
      } catch (IOException e) {
        throw new UncheckedIOException(e);
      }
    }
    lcgStatus = pureSat.solve();
    if (lcgStatus == CdclSolver.SAT && !rootFixpoint()) {
      // the store's other constraints fail at the root: no solution
      lcgStatus = CdclSolver.UNSAT;
    }
    if (lcgStatus == CdclSolver.SAT) {
      assert propagated() : "executePureClauseSearch opens a level with propagation queued";
      cnf.fixStore(store);
      printSolution();
    }
    return numberSolutions > 0;
  }

  // the variables of the CNF that the store leaves free once the model is built: those the
  // detectors dropped, and those a detector freed without listing them (Tables.clausalFreed, the
  // Boolean c of a copy that PartialCopyDetector merged) while unfixed and in no constraint and no
  // collected clause. Not a variable of a replaced item that the replacement constrains as before
  // (a duplicate, a clique of disequalities, merged tables, folded rows): when its constraints are
  // posted as domain pruning or are entailed at the root, the store constrains it as the CNF does.
  // The CNF still defines them, so the reductions that keep only some solutions of the store
  // (symmetry breaking, dominance, the component split) may fix them to values that no solution of
  // the clauses takes
  private Set<Var> clausalDropped(ClausalModel cnf) {
    Set<Var> dropped = Collections.newSetFromMap(new IdentityHashMap<>());
    dropped.addAll(dictionary.unusedVariables);
    Set<Var> inClauses = null;
    for (IntVar x : cnf.variables()) {
      if (x.singleton() || x.sizeConstraints() > 0 || !dictionary.clausalFreed.contains(x)) {
        continue;
      }
      if (inClauses == null) {
        inClauses = Collections.newSetFromMap(new IdentityHashMap<>());
        for (IntVar[][] clause : sat.collectedClauses()) {
          for (IntVar[] side : clause) {
            inClauses.addAll(Arrays.asList(side));
          }
        }
      }
      if (!inClauses.contains(x)) {
        dropped.add(x);
      }
    }
    return dropped;
  }

  /**
   * Solves the CNF of a satisfaction model over small domains ({@link ClausalCompiler}) with JaSAT,
   * and prints its solution with the store's variables fixed to it, once the store's constraints
   * and collected clauses accept it.
   *
   * @return true when JaSAT decided the model or ran out of time; false when its solution was
   *     rejected, and the model is then solved as without the compilation
   */
  private boolean executeClausalSearch(ClausalModel cnf) {
    // the variables the store leaves free: the store may have fixed them to values that are not
    // those of a solution of the clauses
    Set<Var> dropped = clausalDropped != null ? clausalDropped : clausalDropped(cnf);
    CdclSolver solver = cnf.solver(dropped);
    if (options.debug()) {
      FzConsole.println("% clausal model: " + cnf.numVars() + " variables solved by JaSAT");
    }
    setClausalDeadline(solver);
    String dump = System.getProperty("org.jacop.fz.clausal.dump");
    if (dump != null) {
      try (java.io.Writer w = Files.newBufferedWriter(Path.of(dump))) {
        cnf.writeDimacs(w);
      } catch (IOException e) {
        throw new UncheckedIOException(e);
      }
    }
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      int level = store.level;
      if (!rootFixpoint()) {
        // the store fails at the root: the search without the compilation reports it
        return false;
      }
      assert propagated() : "executeClausalSearch opens a level with propagation queued";
      if (!cnf.fix(store, solver, dropped) || !diveConsistency() || !fixRest() || !clausesHold()) {
        // not a solution of the store: a compilation error, reported, and solved without it; a
        // check stopped at the time-out rejects nothing, and the search then times out
        if (!store.isConsistencyCut()) {
          FzConsole.printlnErr(
              "%% clausal model: solution rejected by the store; solving without it");
        }
        store.removeLevel(store.level);
        store.setLevel(level);
        return false;
      }
    }
    pureSat = solver;
    clausalSolved = true;
    lcgStatus = status;
    if (status == CdclSolver.SAT) {
      printSolution();
    }
    return true;
  }

  // fixes the declared variables the clauses do not cover (in no constraint) to their least values
  private boolean fixRest() {
    for (Var v : declaredVariables()) {
      if (v instanceof IntVar x && !x.singleton()) {
        x.domain.in(store.level, x, x.min(), x.min());
        if (!diveConsistency()) {
          return false;
        }
      }
    }
    // and the set variables, which no clause covers either, to their least sets
    DefaultSearchVars declared = new DefaultSearchVars(dictionary);
    declared.defaultVars();
    for (SetVar s : declared.getSetVars()) {
      if (!s.singleton()) {
        s.domain.inValue(store.level, s, s.dom().glb());
        if (!diveConsistency()) {
          return false;
        }
      }
    }
    return true;
  }

  // every collected clause holds for the fixed variables
  private boolean clausesHold() {
    for (IntVar[][] clause : sat.collectedClauses()) {
      boolean holds = false;
      for (int side = 0; side < 2 && !holds; side++) {
        for (IntVar x : clause[side]) {
          if (!x.singleton()) {
            continue;
          }
          if ((x.value() == 1) == (side == 0)) {
            holds = true;
            break;
          }
        }
      }
      if (!holds && clause[0].length + clause[1].length > 0) {
        boolean open = false;
        for (IntVar[] part : clause) {
          for (IntVar x : part) {
            open |= !x.singleton();
          }
        }
        if (!open) {
          return false;
        }
      }
    }
    return true;
  }

  // the 0/1 and integer variables of the model in the order of their declarations
  private Var[] declaredVariables() {
    DefaultSearchVars declared = new DefaultSearchVars(dictionary);
    declared.defaultVars();
    Var[] order = new Var[declared.boolVars.length + declared.intVars.length];
    System.arraycopy(declared.boolVars, 0, order, 0, declared.boolVars.length);
    System.arraycopy(declared.intVars, 0, order, declared.boolVars.length, declared.intVars.length);
    return order;
  }

  // the SAT solver of lazy clause generation, or the one of a model of clauses alone
  private CdclSolver lcgSat() {
    return lcg != null ? lcg.sat() : pureSat;
  }

  // set when LCG free search was stopped for making too few conflicts
  private volatile boolean lcgSlow;
  // when LCG last raised the bound on the objective (CdclSolver.now of the LCG solver)
  private volatile long lcgBoundRaised;
  // the bounds LCG raised, with their times (CdclSolver.now), oldest first
  private final ArrayDeque<long[]> lcgBounds = new ArrayDeque<>();
  // the bound on the objective when the check of LCG's speed started
  private long lcgStartBound;
  // set when LCG with a solution was kept for its deep descents ({@link DeepDescents})
  private boolean lcgSlowDeep;
  // lcg-slow-depth, lcg-slow-depth-rate and lcg-slow-depth-length
  private DeepDescents slowDeep = new DeepDescents(0, 0, 0);
  // set when LCG free search gave way without a solution, for making too few conflicts
  private volatile boolean lcgSlowUnsolved;
  // the checks of LCG's speed that found it slow but let it go on, because it made progress
  private volatile int lcgSlowDeferred;
  // what free search needs of the LCG solver it took over from: the solver itself, with its
  // clauses and per-variable literal maps, is dropped (rcpsp-wet-diverse j90_48_4 under -f kept
  // 2.35 million variables' worth of it while the clauses were posted again, and ran out of 4 GB)
  private SlowLcg slowLcg;

  /**
   * The LCG solver that gave way to search without learning, as far as free search and the
   * statistics need it.
   *
   * @param conflicts the conflicts of LCG search
   * @param decisions the decisions of LCG search, its nodes in the statistics
   * @param peakSearchDepth the peak decision level of LCG search, its depth in the statistics
   * @param deadline the deadline of LCG search, a time of its clock
   * @param clock the clock of LCG search, still running
   */
  // the JaSAT solver of the clausal model, kept for the virtual time the run spent
  private CdclSolver clausalSat;

  // sets the time-out of the JaSAT solver of the clausal model
  private void setClausalDeadline(CdclSolver solver) {
    clausalSat = solver;
    if (options.getTimeOut() > 0 && CdclSolver.VIRTUAL_CLOCK) {
      solver.setDeadline(solver.now() + options.getTimeOut() * 1_000_000L);
    } else if (options.getTimeOut() > 0) {
      solver.setDeadline(System.nanoTime() + options.getRemainingTimeOut() * 1_000_000L);
    }
  }

  /**
   * The virtual milliseconds the run spent of its time-out under the virtual clock. Each engine
   * counts the time-out on its own clock: the depth-first and free searches the calls of
   * consistency since the search started, LCG and JaSAT the work of their solver from its start,
   * which goes on counting the work of the store once LCG gave way. LCG and JaSAT get the whole
   * time-out on their clock whatever ran before them, so once one ran its clock is the one that
   * ends the run, and the calls of consistency, which also count the propagation inside LCG, are
   * not; without them the calls are.
   *
   * @return the milliseconds
   */
  long virtualMillisSpent() {
    long sat = -1;
    LcgSolver solver = lcg;
    if (solver != null) {
      sat = solver.sat().now() / 1_000_000L;
    }
    SlowLcg slow = slowLcg;
    if (slow != null) {
      sat = Math.max(sat, slow.now() / 1_000_000L);
    }
    for (CdclSolver s : new CdclSolver[] {pureSat, clausalSat}) {
      if (s != null) {
        sat = Math.max(sat, s.now() / 1_000_000L);
      }
    }
    return sat >= 0 ? sat : options.virtualSearchMillisSpent();
  }

  record SlowLcg(
      long conflicts, long decisions, int peakSearchDepth, long deadline, LongSupplier clock) {
    static SlowLcg of(LcgSolver solver) {
      return new SlowLcg(
          solver.sat().conflicts,
          solver.sat().decisions,
          solver.sat().peakSearchDepth,
          solver.sat().deadline(),
          solver.sat().stoppedClock());
    }

    // read like the SAT solver it stands for, so the code that read the solver stays as it was
    SlowLcg sat() {
      return this;
    }

    long now() {
      return clock.getAsLong();
    }
  }

  private long lcgStart;

  // the wait of the slow LCG check (nanoseconds of CdclSolver.now), and the time before which it
  // makes no check: a check that finds LCG still in its root propagation starts the wait again
  private long slowCheckWait;
  private long slowCheckFrom;
  // the wait before the first check after LCG's root propagation (the early check when it is on)
  private long slowCheckFirst;

  // the part of the time-out that must be left for LCG free search to give way to free search
  // without learning
  private static final double SLOW_LCG_MIN_LEFT = 0.1;

  // Setting up free search on a large model takes seconds: nside MEDIUM_1000_100 gave way 0.5 s
  // before a time-out of 20 s and ended 2.9 s after it. The check used to be that some time was
  // left, which always held, so free search also started after the time-out.
  private boolean tooLateForFreeSearch(LcgSolver solver) {
    if (options.getTimeOut() <= 0) {
      return false;
    }
    long left =
        CdclSolver.VIRTUAL_CLOCK
            ? (solver.sat().deadline() - solver.sat().now()) / 1_000_000L
            : options.getRemainingTimeOut();
    return left < SLOW_LCG_MIN_LEFT * options.getTimeOut();
  }

  /**
   * Starts the check of LCG free search's speed: at a share of the time limit (lcg-slow-at), a
   * search with fewer conflicts per second than lcg-slow-rate is stopped, and {@link
   * #continueWithoutLcg} goes on without learning. On ptv each dive of LCG assigns about 2,000
   * passengers for one conflict, and CountValues rescans its list on each change: about 3 conflicts
   * a second, so the first branch-and-bound run never ends and neighbourhood search never starts.
   * Free search without learning restarts on failures and runs neighbourhoods from the start.
   *
   * <p>On the 59 instances of the free-search kit (mznbench and lost-free) still running after 6 of
   * 60 s, the switch at 100 conflicts/s won 16 and lost 12 comparisons with two runs of LCG, at 300
   * won 28 and lost 15; the losses were mostly proofs LCG completes later (rcpsp 08, network,
   * minimal-decision-sets australian) and cutstock's first solution, the wins tdtsp (19,800 to
   * 12,800), cvrp, flexible-jobshop, crosswords, largescheduling and celar. Below 50 conflicts/s
   * and with a solution, 12 switch: 7 end better than both runs of LCG, 3 worse (cargo challenge08
   * and 16, jobshop swv07) and 2 equal.
   *
   * <p>Since 2026-11 the rate is 300 conflicts/s, and a slow search gives way only when it also
   * stopped making progress (see {@link #stillProgressing}): during the last lcg-slow-stall share
   * of the time limit it raised no bound and its best cost fell by less than lcg-slow-gain of
   * itself. At 600 s on the 17 instances where a check at 300 fires (15 of the wide set and
   * unit-commitment L10, L15): unit-commitment L10 2.97M to 1,703,450 (the optimum), L12 3.05M to
   * 1.49M, L15 96.0M to 43.2M, ihtc kletzander i09 8,310 to 7,135, stable-goods s-d19 (maximised)
   * 7,304 to 7,186. On ma-path-finding LCG makes about 14 conflicts/s while core-guided search
   * raises the bound, so it goes on.
   *
   * <p>Without a solution, LCG goes on at any rate above lcg-slow-unsolved (30 conflicts/s), since
   * it may find a first solution that free search without learning misses (cutstock type16 TEST9).
   * Below it, it gives way: on ihtc-2024-marte i14 (MiniZinc Challenge 2025) LCG makes about 10
   * conflicts/s and found no solution in 1200 s, while the search annotation without learning finds
   * one in under 30 s. Fixed search (without -f) makes only this check: without a solution it gives
   * way to the annotation's search without learning ({@link #continueFixedWithoutLcg}), and with
   * one it keeps LCG.
   *
   * @param costVar the cost variable
   * @param unsolvedOnly true for fixed search, which gives way only without a solution
   * @return the thread of the check, or null when it is off
   */
  private Thread slowLcgCheck(Var costVar, boolean unsolvedOnly) {
    double rate = Double.parseDouble(options.freeConfig("lcg-slow-rate", "300"));
    double at = Double.parseDouble(options.freeConfig("lcg-slow-at", "0.1"));
    double stall = Double.parseDouble(options.freeConfig("lcg-slow-stall", "0.05"));
    double gain = Double.parseDouble(options.freeConfig("lcg-slow-gain", "0.005"));
    lcgBoundGain = Double.parseDouble(options.freeConfig("lcg-slow-bound-gain", "0.0005"));
    double unsolvedRate = Double.parseDouble(options.freeConfig("lcg-slow-unsolved", "30"));
    double perLiteral = Double.parseDouble(options.freeConfig("lcg-slow-literal", "5"));
    slowDeep =
        new DeepDescents(
            Double.parseDouble(options.freeConfig("lcg-slow-depth", "100")),
            Double.parseDouble(options.freeConfig("lcg-slow-depth-rate", "50")),
            Double.parseDouble(options.freeConfig("lcg-slow-depth-length", "200")));
    if (costVar == null) {
      // fixed search backtracks the annotation's decisions about one level a conflict whatever
      // learning cuts, so the probe cannot tell; on the 53 satisfaction instances of the wide set
      // at 240 s it lost 2 instances and 9 % of the time there
      return unsolvedOnly ? fixedSatisfactionTaste(lcg, false) : satisfactionProbe(lcg);
    }
    if (unsolvedOnly && !CdclSolver.VIRTUAL_CLOCK) {
      // fixed optimisation without a solution tastes the search without learning as fixed
      // satisfaction does: before its first solution it is the same search for any solution. The
      // checks below run in a thread, the taste from the solver's alarm
      fixedSatisfactionTaste(lcg, true);
    }
    if (rate <= 0 || options.getTimeOut() <= 0) {
      return null;
    }
    LcgSolver solver = lcg;
    lcgStart = solver.sat().now();
    lcgBoundRaised = Long.MIN_VALUE;
    lcgStartBound = costVar instanceof IntVar c ? c.min() : 0;
    long stallNanos = (long) (stall * options.getTimeOut() * 1_000_000L);
    long limit = CdclSolver.VIRTUAL_CLOCK ? options.getTimeOut() : options.getRemainingTimeOut();
    long regularWait = (long) (at * limit);
    if (regularWait <= 0) {
      // lcg-slow-at=0: free search without learning from the start, after LCG's root propagation
      lcgSlow = true;
      solver.stop();
      return null;
    }
    lcgHopelessRate = Double.parseDouble(options.freeConfig("lcg-hopeless-rate", "1"));
    double hopelessAt = Double.parseDouble(options.freeConfig("lcg-hopeless-at", "0.02"));
    lcgRegularCheck = lcgStart + regularWait * 1_000_000L;
    long wait =
        lcgHopelessRate > 0 && hopelessAt > 0 && hopelessAt < at
            ? Math.max(1, (long) (hopelessAt * limit))
            : regularWait;
    slowCheckWait = regularWait * 1_000_000L;
    slowCheckFirst = wait * 1_000_000L;
    slowCheckFrom = Long.MIN_VALUE;
    // the best cost printed at each check, to measure the gain over the last window
    ArrayDeque<long[]> costs = new ArrayDeque<>();
    if (CdclSolver.VIRTUAL_CLOCK) {
      // the checks run in the search, at times of its work, so that a run repeats
      Runnable[] check = new Runnable[1];
      check[0] =
          () -> {
            if (slowLcgCheckOnce(
                solver, rate, perLiteral, unsolvedRate, unsolvedOnly, stallNanos, gain, costs)) {
              solver.sat().setAlarm(solver.sat().now() + 500_000_000L, check[0]);
            }
          };
      solver.sat().setAlarm(lcgStart + wait * 1_000_000L, check[0]);
      return null;
    }
    return Thread.ofVirtual()
        .start(
            () -> {
              try {
                Thread.sleep(wait);
                while (slowLcgCheckOnce(
                    solver,
                    rate,
                    perLiteral,
                    unsolvedRate,
                    unsolvedOnly,
                    stallNanos,
                    gain,
                    costs)) {
                  Thread.sleep(500);
                }
              } catch (InterruptedException _) {
                // LCG search ended first
                Thread.currentThread().interrupt();
              }
            });
  }

  // set when LCG stopped under fixed satisfaction search for a taste of the search without learning
  private volatile boolean fixedTasteDue;
  // the input order variables of the annotation and their root domains, whose values are taken in
  // decreasing order when fixedTasteMax
  private IntVar[] fixedTasteVars;
  private IntDomain[] fixedTasteDomains;
  private boolean fixedTasteMax;
  // LCG's position in the annotation's tree when it stopped for the taste
  private double fixedTasteLcgProgress;
  // the outcome of the taste, for the statistics: 0 none, 1 LCG kept, 2 without learning kept
  private int fixedTasteOutcome;
  private double fixedTasteCpProgress;

  /**
   * Starts the taste of a fixed satisfaction search: at a share of the time limit (lcg-fixed-at,
   * 0.05; a negative share turns it off) LCG stops and the annotation's depth-first search without
   * learning runs for a share of LCG's time (lcg-fixed-share, 0.25). Both walk the same tree in the
   * same order, so the one further in it (see {@link #fixedTreePosition}) explored it faster: when
   * the search without learning got further in a quarter of LCG's time than LCG did
   * (lcg-fixed-ratio, 1, scales LCG's position; negative keeps it always) it goes on to the end,
   * otherwise it stops and LCG goes on. Only the order of the positions means something: their
   * sizes are not shares of the work (costas-array 17: 0.00441 and 0.00451 after equal times, while
   * the search without learning makes 15 times the nodes a second). Learning under fixed search
   * backtracks the annotation's decisions about one level a conflict whatever it cuts, so the jumps
   * of the satisfaction probe of free search cannot tell; the position can, but only for an
   * annotation whose tree has a fixed order: one int_search or bool_search with input_order and
   * indomain_min or indomain_max. On costas-array (MiniZinc Challenge 2010, 2011 and 2015) LCG cuts
   * the failures of the search without learning by about 10 % at a 15th of its nodes per second: n
   * = 16 takes 229 s with LCG and 9 s without learning. On the 37 such instances of costas-array
   * and the wide set at 600 s: solved 30 to 33, total time 5,383 to 3,875 s; where LCG goes on
   * (black-hole, solbat, oocsp, nmseq) the taste costs 5 to 13 s. Fixed optimisation without a
   * solution tastes the same way, its search before the first solution being one for any solution,
   * and a solution found in the taste keeps the search without learning: on Sampson.s10.k3
   * (MiniZinc Challenge 2017 community-detection, input_order on the vertices' communities) LCG
   * makes about 3,000 conflicts/s and finds no solution in 1200 s, while the search without
   * learning proves the optimum in 56 s.
   *
   * @param solver the LCG solver
   * @param optimisation true under an objective, where -a and -n ask for improving solutions rather
   *     than for several solutions
   * @return null; the taste runs from an alarm of the solver, in its search
   */
  private Thread fixedSatisfactionTaste(LcgSolver solver, boolean optimisation) {
    double at = Double.parseDouble(options.freeConfig("lcg-fixed-at", "0.05"));
    if (at < 0
        || options.getTimeOut() <= 0
        || restartCalculator != null
        || fixedLabel == null
        || (options.getAll() || options.getNumberSolutions() > 1) && !optimisation
        || !fixedTreeOrder()) {
      if (options.debug()) {
        IO.println(
            "%% no fixed taste: at="
                + at
                + " restart="
                + (restartCalculator != null)
                + " label="
                + fixedLabel
                + " children="
                + (fixedLabel != null && fixedLabel.childSearches != null)
                + " all="
                + options.getAll()
                + " n="
                + options.getNumberSolutions()
                + " item="
                + annotatedSearch);
      }
      return null;
    }
    lcgStart = solver.sat().now();
    long limit = CdclSolver.VIRTUAL_CLOCK ? options.getTimeOut() : options.getRemainingTimeOut();
    long first = Math.max(1, (long) (at * limit));
    solver
        .sat()
        .setAlarm(
            lcgStart + first * 1_000_000L,
            () -> {
              if (numberSolutions == 0 && !tooLateForFreeSearch(solver)) {
                fixedTasteLcgProgress = fixedTreePosition();
                fixedTasteDue = true;
                solver.sat().interrupt();
              }
            });
    return null;
  }

  /**
   * Whether the annotation's tree has a fixed order, in which {@link #fixedTreePosition} tells how
   * far a depth-first search got; if so, keeps its variables and their root values.
   */
  private boolean fixedTreeOrder() {
    SearchItem<T> item = annotatedSearch;
    if (item == null
        || !(INT_SEARCH.equals(item.type()) || BOOL_SEARCH.equals(item.type()))
        || !"input_order".equals(item.varSelection())) {
      return false;
    }
    String value = item.indomain();
    boolean max = "indomain_max".equals(value);
    if (!(max || value == null || "indomain_min".equals(value) || "indomain".equals(value))) {
      return false;
    }
    Var[] vars = item.vars();
    IntVar[] x = new IntVar[vars.length];
    // the domains, not their values: a var int has 2^30 of them
    IntDomain[] domains = new IntDomain[vars.length];
    for (int i = 0; i < vars.length; i++) {
      if (!(vars[i] instanceof IntVar v)) {
        return false;
      }
      x[i] = v;
      domains[i] = v.dom().cloneLight();
    }
    fixedTasteVars = x;
    fixedTasteDomains = domains;
    fixedTasteMax = max;
    return true;
  }

  /**
   * Returns how far a depth-first search in the annotation's tree got, as the share of the tree
   * left of the current node, counting each subtree of a variable's value as an equal share of the
   * subtree of its parent (the lexicographic position of the current values in their root order):
   * the variables are read in input order while fixed, each at the rank of its value among its root
   * values. Search with and without learning take the same decisions in this order, so the shares
   * they reach in the same time compare their speeds.
   *
   * @return the position, from 0 to 1
   */
  private double fixedTreePosition() {
    double position = 0;
    double width = 1;
    for (int i = 0; i < fixedTasteVars.length && width > 1e-300; i++) {
      IntVar x = fixedTasteVars[i];
      if (!x.singleton()) {
        break;
      }
      IntDomain d = fixedTasteDomains[i];
      int size = d.getSize();
      if (size <= 1) {
        continue;
      }
      int v = x.value();
      if (!d.contains(v)) {
        break;
      }
      // the rank of v among the root values, counted by intervals
      long below = 0;
      for (IntervalEnumeration e = d.intervalEnumeration(); e.hasMoreElements(); ) {
        Interval interval = e.nextElement();
        if (interval.max() < v) {
          below += (long) interval.max() - interval.min() + 1;
        } else {
          below += (long) v - interval.min();
          break;
        }
      }
      long rank = fixedTasteMax ? size - 1 - below : below;
      width /= size;
      position += rank * width;
    }
    return position;
  }

  /**
   * Runs the taste of {@link #fixedSatisfactionTaste}: the annotation's search without learning,
   * with the clauses of the store, for as long as LCG ran; it goes on to the end when it got
   * further in the tree than LCG by lcg-fixed-ratio, otherwise LCG goes on.
   */
  private boolean tasteFixedWithoutLearning(Var costVar) {
    fixedTasteDue = false;
    CdclSolver sat = lcg.sat();
    double share = Double.parseDouble(options.freeConfig("lcg-fixed-share", "0.25"));
    long tasteMillis = Math.max(1, (long) (share * (sat.now() - lcgStart) / 1_000_000L));
    double ratio = Double.parseDouble(options.freeConfig("lcg-fixed-ratio", "1"));
    double lcgPosition = fixedTasteLcgProgress;
    long tasteEnd = System.currentTimeMillis() + tasteMillis;
    // under the virtual clock the taste counts the calls of consistency at the rate of free search,
    // so that it stops at the same node whatever the load of the machine
    long tasteEndCalls =
        store.numberConsistencyCalls + tasteMillis * FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
    DepthFirstSearch<T> label = fixedLabel;
    ConsistencyListener previous = label.getConsistencyListener();
    boolean[] decided = {false};
    boolean[] keep = {false};
    label.setConsistencyListener(
        new ConsistencyListener() {
          @Override
          public boolean executeAfterConsistency(boolean consistent) {
            boolean c =
                previous == null ? consistent : previous.executeAfterConsistency(consistent);
            if (!decided[0]
                && (CdclSolver.VIRTUAL_CLOCK
                    ? store.numberConsistencyCalls >= tasteEndCalls
                    : System.currentTimeMillis() >= tasteEnd)) {
              decided[0] = true;
              fixedTasteCpProgress = fixedTreePosition();
              // a negative ratio keeps it whatever the positions (for tests); under an objective
              // a solution LCG did not find keeps it too, as the positions after it compare no
              // longer
              keep[0] =
                  ratio < 0 || fixedTasteCpProgress > ratio * lcgPosition || numberSolutions > 0;
              if (!keep[0]) {
                // a time-out of 0 stops the search only once the wall clock has moved on by a
                // millisecond; under the virtual clock it stops at the next node
                long stop = CdclSolver.VIRTUAL_CLOCK ? -1 : 0;
                label.setTimeOutMilliseconds(stop);
                if (label.childSearches != null) {
                  // the completion of the variables the annotation leaves stops too
                  for (Search<? extends Var> child : label.childSearches) {
                    child.setTimeOutMilliseconds(stop);
                  }
                }
              }
            }
            return c;
          }

          @Override
          public void setChildrenListeners(ConsistencyListener[] children) {
            // no children
          }

          @Override
          public void setChildrenListeners(ConsistencyListener child) {
            // no children
          }
        });
    if (options.debug()) {
      IO.println(
          "%% LCG stopped after "
              + sat.conflicts
              + " conflicts at position "
              + lcgPosition
              + "; "
              + tasteMillis
              + " ms of the annotation's search without learning");
    }
    boolean found;
    int root = store.level;
    store.setLevel(root + 1);
    Runnable giveBack = lcg.lend();
    try {
      for (IntVar[][] clause : this.sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      found = executeNonRestartSearch(label, fixedSelect, costVar, fixedSolveType);
    } finally {
      label.setConsistencyListener(previous);
      store.removeLevel(root + 1);
      store.setLevel(root);
      giveBack.run();
    }
    fixedTasteOutcome = keep[0] || !decided[0] ? 2 : 1;
    if (RucopTrace.LCG_STATISTICS) {
      RucopTrace.line(
          "%% rucop_taste millis="
              + tasteMillis
              + " lcg="
              + Long.toHexString(Double.doubleToLongBits(lcgPosition))
              + " cp="
              + Long.toHexString(Double.doubleToLongBits(fixedTasteCpProgress))
              + " decided="
              + decided[0]
              + " outcome="
              + fixedTasteOutcome
              + " found="
              + found
              + " timeout="
              + label.timeOutOccured
              + " nodes="
              + label.getNodes()
              + " failures="
              + label.getWrongDecisions());
    }
    if (options.debug()) {
      IO.println(
          "%% search without learning at position "
              + fixedTasteCpProgress
              + (fixedTasteOutcome == 2 ? ": kept" : ": LCG goes on"));
    }
    boolean exhausted = !label.timeOutOccured;
    // an LDS or credit search that ended explored only a part of the tree: LCG goes on
    boolean explored = exhausted && annotationExploresAll();
    if (found || numberSolutions > 0) {
      if (costVar == null || explored) {
        lcgStatus = CdclSolver.SAT;
        return true;
      }
      if (!exhausted || options.getRemainingTimeOut() <= 0) {
        // under an objective the search without learning proves the optimum only at its end
        lcgStatus = CdclSolver.UNKNOWN;
        return true;
      }
    } else if (explored) {
      // the search without learning explored the whole tree
      lcgStatus = CdclSolver.UNSAT;
      return false;
    } else if (!exhausted && fixedTasteOutcome == 2 || options.getRemainingTimeOut() <= 0) {
      lcgStatus = CdclSolver.UNKNOWN;
      return false;
    }
    label.timeOutOccured = false;
    if (costVar == null) {
      lcgStatus = lcg.solve();
    } else {
      int status = lcg.minimize((IntVar) costVar);
      // after solutions of the search without learning, no better one proves the best optimal
      lcgStatus = numberSolutions > 0 && status != CdclSolver.UNKNOWN ? CdclSolver.SAT : status;
    }
    if (RucopTrace.LCG_STATISTICS) {
      LcgReport.phase("resumed", lcg, lcgStatus, lcgSlow, fixedTasteDue);
    }
    return numberSolutions > 0;
  }

  /**
   * Starts the probe of a satisfaction search with learning (no objective): at shares of the time
   * limit (lcg-sat-at, then doubling; 0 gives way at once, a negative share turns it off), it reads
   * how far the conflicts of LCG jump back and gives way to search without learning when learning
   * does not cut the tree (see {@link #learningCutsLittle}).
   *
   * @param solver the LCG solver
   * @return the thread of the probe, or null when it is off or runs on the virtual clock
   */
  private Thread satisfactionProbe(LcgSolver solver) {
    String mode = options.freeConfig("lcg-sat-probe", "on");
    double at = Double.parseDouble(options.freeConfig("lcg-sat-at", "0.1"));
    if ("off".equals(mode) || at < 0 || options.getTimeOut() <= 0) {
      return null;
    }
    boolean act = !"report".equals(mode);
    if (at == 0 && act) {
      // lcg-sat-at=0: search without learning from the start, after LCG's root propagation
      lcgSlow = true;
      lcgSlowUnsolved = true;
      solver.stop();
      return null;
    }
    boolean report = !act || options.debug() || options.searchStatistics();
    lcgStart = solver.sat().now();
    long limit = CdclSolver.VIRTUAL_CLOCK ? options.getTimeOut() : options.getRemainingTimeOut();
    long first = (long) (at * limit);
    if (first <= 0) {
      return null;
    }
    if (CdclSolver.VIRTUAL_CLOCK) {
      Runnable[] check = new Runnable[1];
      long[] next = {first};
      check[0] =
          () -> {
            if (satisfactionProbeOnce(solver, act, report)) {
              next[0] *= 2;
              solver.sat().setAlarm(lcgStart + next[0] * 1_000_000L, check[0]);
            }
          };
      solver.sat().setAlarm(lcgStart + first * 1_000_000L, check[0]);
      return null;
    }
    return Thread.ofVirtual()
        .start(
            () -> {
              try {
                long slept = 0;
                long next = first;
                do {
                  Thread.sleep(next - slept);
                  slept = next;
                  next *= 2;
                } while (satisfactionProbeOnce(solver, act, report));
              } catch (InterruptedException _) {
                // LCG search ended first
                Thread.currentThread().interrupt();
              }
            });
  }

  /**
   * Makes one probe of a satisfaction search with learning.
   *
   * @return true if the probe is to be made again later
   */
  private boolean satisfactionProbeOnce(LcgSolver solver, boolean act, boolean report) {
    CdclSolver sat = solver.sat();
    long conflicts = sat.conflicts;
    double seconds = (sat.now() - lcgStart) / 1e9;
    double level = conflicts == 0 ? 0 : (double) sat.conflictLevels / conflicts;
    double jump = conflicts == 0 ? 0 : (double) sat.backjumpLevels / conflicts;
    double lbd = conflicts == 0 ? 0 : (double) sat.lbdSum() / conflicts;
    boolean weak =
        learningCutsLittle(
            conflicts,
            level,
            jump,
            lbd,
            Double.parseDouble(options.freeConfig("lcg-sat-jump", "1.3")),
            Double.parseDouble(options.freeConfig("lcg-sat-lbd", "0.35")));
    if (report) {
      IO.println(
          String.format(
              Locale.ROOT,
              "%%%%%%mzn-stat: lcgSatProbe=%.1f,%d,%d,%.2f,%.3f,%.2f,%d,%b",
              seconds,
              conflicts,
              sat.decisions,
              level,
              jump,
              lbd,
              sat.propagations,
              weak));
    }
    boolean slices = !"once".equals(options.freeConfig("lcg-sat-handover", "slices"));
    // a search with learning that makes few conflicts a second gets slices without learning too:
    // XCSP 2026 Antichain1-126-09 and 252-10 make 7 to 90 conflicts/s, jump back 2 to 14 levels
    // (learning looks useful) and stay open in 600 s, while search without learning solves them
    // in 20 and 88 s. Below 100 conflicts/s on the satisfaction data of the probe (topic and
    // hold-out sets, 240 s), search without learning also won nmseq 202 and 395 and magic-sequence
    // n500; LCG won Dominoes-table-45-204 (55 s), which alternation leaves at least half the time
    double slowRate = Double.parseDouble(options.freeConfig("lcg-sat-slow", "100"));
    boolean slow = slices && seconds > 0 && conflicts < slowRate * seconds;
    if (act && (weak || slow) && !tooLateForFreeSearch(solver)) {
      if (!slices) {
        // the hand-over of jacop #755: search without learning to the end
        lcgSlow = true;
        lcgSlowUnsolved = true;
        solver.stop();
      } else {
        // learning that looks like chronological backtracking gives search without learning twice
        // LCG's time, a slow LCG search as much as LCG's
        lcgSliceShare =
            Double.parseDouble(
                options.freeConfig(
                    weak ? "lcg-sat-cp-share" : "lcg-sat-slow-share", weak ? "3" : "1"));
        lcgSliceDue = true;
        solver.sat().interrupt();
      }
      return false;
    }
    return !tooLateForFreeSearch(solver);
  }

  // set when a fast LCG free search gave way because learning cut its tree too little, for the
  // statistics
  private volatile boolean lcgWeak;

  /**
   * Whether learning cuts the tree of an optimisation free search too little to pay for its cost
   * per node, by the test of satisfaction searches ({@link #learningCutsLittle}) on the conflicts
   * so far, with its own thresholds lcg-opt-jump and lcg-opt-lbd (a negative jump turns it off). On
   * the 2017 community-detection instances of the MiniZinc Challenge, whose objective is a sum of
   * pair weights of about 10,000 kept within a window of 10 to 103 above a constant, LCG makes
   * 4,000 conflicts/s, jumps back 1.05 to 1.2 levels a conflict with an LBD of 0.65 to 0.8 times
   * the depth, and plain CP makes 100 times its nodes per second: at 240 s Sampson.s10.k3 is proved
   * (10) in 13 s without learning and stays at 6 to 8 with LCG; Strike.s2.k8 is proved in 4 to 8 s
   * instead of 23 to 245 s; dolphin.s62.k3 reaches 65 instead of 43 to 49.
   *
   * @param solver the LCG solver
   * @param now the time of the check (CdclSolver.now of the LCG solver)
   * @return true if search without learning should take over once LCG stops making progress
   */
  private boolean optimisationLearningCutsLittle(LcgSolver solver, long now) {
    double maxJump = Double.parseDouble(options.freeConfig("lcg-opt-jump", "1.3"));
    String mode = options.freeConfig("lcg-opt-probe", "on");
    if (maxJump <= 0 || "off".equals(mode)) {
      return false;
    }
    CdclSolver sat = solver.sat();
    long conflicts = sat.conflicts;
    if (conflicts == 0) {
      return false;
    }
    double level = (double) sat.conflictLevels / conflicts;
    double jump = (double) sat.backjumpLevels / conflicts;
    double lbd = (double) sat.lbdSum() / conflicts;
    boolean weak =
        learningCutsLittle(
            conflicts,
            level,
            jump,
            lbd,
            maxJump,
            Double.parseDouble(options.freeConfig("lcg-opt-lbd", "0.35")));
    if (!lcgOptProbePrinted && ("report".equals(mode) || options.searchStatistics())) {
      // printed once, at the first check that finds LCG fast enough
      lcgOptProbePrinted = true;
      IO.println(
          String.format(
              Locale.ROOT,
              "%%%%%%mzn-stat: lcgOptProbe=%.1f,%d,%.2f,%.3f,%.2f,%b,%b",
              (now - lcgStart) / 1e9,
              conflicts,
              level,
              jump,
              lbd,
              weak,
              solutionFound));
    }
    return weak && !boundNearlyClosed(bestPrintedCost.get());
  }

  // whether the first check of an optimisation search's learning was printed
  private boolean lcgOptProbePrinted;

  /**
   * Whether learning cuts the tree of a satisfaction search too little to pay for its cost per
   * node. A conflict whose first-UIP clause jumps back about one level, with an LBD close to the
   * depth of the conflict, is a nogood on nearly all decisions of its branch: what depth-first
   * search without learning gets by backtracking, at a fraction of the cost per node (plain CP made
   * 2 to 25 times the nodes per second of LCG on the satisfaction instances of the topic set). On
   * those instances (53 satisfaction instances of the wide set and 77 XCSP CSP instances, 240 s)
   * the searches that plain CP solves sooner jump back 1.0 to 1.4 levels a conflict with an LBD of
   * 0.45 to 1.0 times the depth; those where learning wins clearly (whirlpool, PegSolitaire,
   * Pb-fpga, nonogram, GracefulGraph) jump 1.8 to 15 levels with LBDs of 0.1 to 0.45 times the
   * depth. Searches jumping 1.3 to 1.45 levels lose when they give way on unseen instances (XCSP
   * 2026 CSP and CSPLib: Dominoes, ColoredGrid, RectPacking, car sequencing), so the defaults (jump
   * below 1.3, LBD at least 0.35 times the depth) were fitted on both sets with a cross-validation
   * split by problem family (osolpro benchmarks/satisfaction-holdout).
   *
   * @param conflicts the conflicts so far
   * @param level the mean decision level of a conflict
   * @param jump the mean levels a conflict jumps back
   * @param lbd the mean LBD of a learnt clause
   * @param maxJump the mean jump below which learning may cut too little (lcg-sat-jump)
   * @param minLbdShare the share of the mean depth the mean LBD must reach (lcg-sat-lbd)
   * @return true if search without learning should take over
   */
  static boolean learningCutsLittle(
      long conflicts, double level, double jump, double lbd, double maxJump, double minLbdShare) {
    return conflicts > 0 && level > 0 && jump < maxJump && lbd >= minLbdShare * level;
  }

  /**
   * Makes one check of LCG free search's speed, and stops the search when it is slow and makes no
   * progress.
   *
   * @return true if the check is to be made again later
   */
  private boolean slowLcgCheckOnce(
      LcgSolver solver,
      double rate,
      double perLiteral,
      double unsolvedRate,
      boolean unsolvedOnly,
      long stallNanos,
      double gain,
      ArrayDeque<long[]> costs) {
    long now = solver.sat().now();
    lcgCoreWindow = stallNanos;
    noteCores(solver, now);
    if (now < slowCheckFrom) {
      return true;
    }
    if (solver.sat().decisions == 0 && solver.sat().conflicts == 0) {
      // still in LCG's root propagation, which makes no conflicts: the rate counts from its end.
      // Also with a solution, which a hint before LCG gives (the MaxSAT local search found the
      // optimum 16 of Security-CPS test61, MaxSAT Evaluation 2021, and LCG gave way 0.6 s into its
      // root propagation; kept, it proves the optimum).
      // rna-alignment-k50-23-49 (MaxSAT Evaluation 2024): the extra rows of the root LP took 20 s
      // of the 24 s before the check, LCG gave way at 0 conflicts/s and the search without learning
      // found 536 but no proof in 240 s; LCG kept proves it 15 s after its root propagation
      lcgStart = now;
      slowCheckFrom = now + slowCheckFirst;
      lcgRegularCheck = now + slowCheckWait;
      return true;
    }
    if (now < lcgRegularCheck) {
      return !hopelessLcg(solver, now, unsolvedOnly);
    }
    if (options.debug() && !lcgCheckPrinted) {
      lcgCheckPrinted = true;
      IO.println(
          "%% LCG speed check: "
              + solver.sat().conflicts
              + " conflicts, "
              + solver.sat().decisions
              + " decisions in "
              + String.format(Locale.ROOT, "%.1f", (now - lcgStart) / 1e9)
              + " s, "
              + (solutionFound ? "with" : "without")
              + " a solution");
    }
    // LCG gives way only with a solution to hand over: without one, the check is made again until
    // LCG has one or is no longer slow. cutstock type16 TEST9 found its first solution with LCG at
    // 37 s and none without
    if (tooLateForFreeSearch(solver)) {
      return false;
    }
    boolean weak = false;
    if (solver.sat().conflicts
        >= slowRate(solver.sat().conflicts, solver.sat().learntLiterals, rate, perLiteral)
            * (now - lcgStart)
            / 1e9) {
      // fast enough; it still gives way when learning cuts the tree too little to pay for its cost
      // per node, and it stopped making progress
      weak = !unsolvedOnly && optimisationLearningCutsLittle(solver, now) && solutionFound;
      if (!weak || "report".equals(options.freeConfig("lcg-opt-probe", "on"))) {
        return false;
      }
    }
    long cost = bestPrintedCost.get();
    costs.addLast(new long[] {now, cost});
    while (costs.size() > 1 && now - costs.peekFirst()[0] > stallNanos) {
      costs.removeFirst();
    }
    if (solutionFound && unsolvedOnly) {
      // fixed search keeps LCG once it has a solution
      return false;
    } else if (solutionFound
        && slowDeep.holds(
            solver.sat().conflicts,
            solver.sat().decisions,
            solver.solutions,
            solver.sat().learntLiterals,
            (now - lcgStart) / 1e9)) {
      lcgSlowDeep = true;
      return false;
    } else if (solutionFound) {
      long before = lcgCostAt(now - stallNanos, costs.peekFirst()[1]);
      long raised =
          boundGained(now, stallNanos, lcgBoundGain, cost) ? lcgBoundRaised : Long.MIN_VALUE;
      if (stillProgressing(now, stallNanos, gain, raised, before, cost)) {
        lcgSlowDeferred++;
      } else if (coresRising(now)) {
        lcgSlowCoreKeeps++;
      } else {
        lcgWeak = weak;
        lcgSlow = true;
        sliceInsteadOfHandOver();
        solver.stop();
        return false;
      }
    } else if ((solver.sat().conflicts < unsolvedRate * (now - lcgStart) / 1e9
            || !unsolvedOnly && unsolvedLate(now))
        && !keptForCores(now)) {
      lcgSlowUnsolved = true;
      lcgSlow = true;
      solver.stop();
      return false;
    }
    return true;
  }

  // the cores of LCG's core-guided phase at the last check of its speed, and when their number
  // last grew (CdclSolver.now of the LCG solver)
  private long lcgCoresSeen;
  private long lcgCoreRoseAt = Long.MIN_VALUE;
  // the window in which a core keeps a slow LCG (the stall window of the speed check)
  private long lcgCoreWindow;
  // the checks that kept a slow LCG because its core-guided phase found a core in the window
  private long lcgSlowCoreKeeps;

  // notes a growth of the number of cores of LCG's core-guided phase
  private void noteCores(LcgSolver solver, long now) {
    CoreSearch core = solver.coreSearch();
    if (core != null && core.cores > lcgCoresSeen) {
      lcgCoresSeen = core.cores;
      lcgCoreRoseAt = now;
    }
  }

  /**
   * Whether the core-guided phase of LCG found a core within the window of the speed check. Each
   * core is a proof that raises the lower bound, made with few conflicts, often none, since the
   * assumptions fail by propagation: on security-witness FlexScan-DA (MaxSAT Evaluation 2021) LCG
   * raised the bound from 0 to 8 of the optimum 9 with one conflict in 20 s and gave way to search
   * without learning, which ended at 63,468; RBAC role_university and haplotyping-pedigrees gave
   * way the same way in their first cores.
   */
  private boolean coresRising(long now) {
    return lcgCoreRoseAt != Long.MIN_VALUE && now - lcgCoreRoseAt <= lcgCoreWindow;
  }

  /**
   * Whether the core-guided phase of LCG has found a core. Its cores raise the lower bound by
   * propagation under assumptions, with few conflicts or none, so the conflict rate of the early
   * check says nothing of its progress, and a phase that found a core is left to the regular check,
   * which also weighs the bound it raised. On XCSP 2022 MultiAgentPathFinding-table-g32-p10-a20 the
   * phase raised the bound from 20 to 277 in 12 cores and 2 conflicts by 6 s; the early check (2
   * conflicts in 21 s) stopped LCG and free search without learning ended at 1,379 or worse, while
   * LCG kept proves the optimum 426 in about 100 s.
   */
  private static boolean coresFound(LcgSolver solver) {
    CoreSearch core = solver.coreSearch();
    return core != null && core.cores > 0;
  }

  // coresRising, counted as a check that kept LCG
  private boolean keptForCores(long now) {
    if (!coresRising(now)) {
      return false;
    }
    lcgSlowCoreKeeps++;
    return true;
  }

  /**
   * The rule that keeps a slow LCG with a solution that makes few conflicts only because it goes
   * deep between them, and is kept whatever its rate: at least lcg-slow-depth decisions per
   * conflict on average (default 100; 0 = off), and more conflicts than solutions, so that its long
   * descents end mostly in conflicts it learns from. Free search without learning takes far longer
   * for each descent there: on cable_tree_wiring A073 (MiniZinc Challenge 2020, 38,808 reified
   * comparisons) LCG made 16 conflicts/s with about 1,000 decisions per conflict and gave way at 74
   * s of 600; search without learning made about 80 failures/s and ended at 304-335M, while LCG
   * kept proved the optimum 225,905,728 in 318-329 s (OR-Tools free search: 342 s). Of the 48
   * optimisation instances of the wide set that reach the check at 240 s, 6 go 100 or more
   * decisions deep: celar graph11, ihtc-2024-kletzander i09 and rcpsp-wet-diverse j60 end better
   * with LCG kept; unit-commitment L12 goes 31,600 deep but finds a solution 45 better at almost
   * every descent (1,074 solutions against 126 conflicts at the check) and ends at 1,598M instead
   * of 1.49M when kept, so it still gives way; rect-euler, which gains from the hand-over, makes 76
   * decisions per conflict. The learnt clauses must also be short, at most lcg-slow-depth-length
   * literals on average (default 200), so that what LCG learns at each conflict prunes much:
   * warehouse olil4 (MiniZinc Challenge 2026), the only instance of the wide set where the rule
   * fired without this limit (-f, 600 s), goes 110-140 decisions deep but learns clauses of about
   * 10,000 literals from its global cardinality failures, and kept it ended at 59,606-69,660
   * instead of 52,729-53,714 (3 seeds). When the rule fires, A073 learns clauses of 30 literals on
   * average, ihtc i09 35 and rcpsp-wet-diverse j60 6.
   *
   * @param depth lcg-slow-depth, the decisions per conflict from which the rule holds, 0 = off
   * @param rate lcg-slow-depth-rate, the conflicts per second below which the rule holds
   * @param length lcg-slow-depth-length, the longest average learnt clause for which the rule holds
   */
  record DeepDescents(double depth, double rate, double length) {

    /**
     * Whether LCG goes deep enough between its conflicts to be kept.
     *
     * @param conflicts the conflicts of LCG so far
     * @param decisions the decisions of LCG so far
     * @param solutions the solutions of LCG so far
     * @param learntLiterals the literals of the clauses LCG learnt so far
     * @param seconds the time of LCG so far
     * @return true if LCG is to be kept
     */
    boolean holds(
        long conflicts, long decisions, long solutions, long learntLiterals, double seconds) {
      return depth > 0
          && conflicts > solutions
          && decisions >= depth * conflicts
          && conflicts < rate * seconds
          && learntLiterals <= length * conflicts;
    }
  }

  // the best cost printed before each solution of LCG that improved it, with the time of that
  // solution (CdclSolver.now of the LCG solver)
  private final ArrayDeque<long[]> lcgImprovements = new ArrayDeque<>();

  /**
   * The best cost printed at a time {@code t} of the LCG solver, from the solutions LCG improved it
   * with. The checks of LCG's speed sample the best cost only from the first check on, so a check
   * made right after LCG found its first or a better solution saw no gain over its window. With -f
   * at 240 s, celar graph11 (MiniZinc Challenge 2013) gave way at 24 s and ended at 13,387, and
   * with the solutions before the first check counted it keeps LCG and ends at 3,080;
   * team-assignment data3_5_31 (2022) was not proved and is proved in 63 s.
   *
   * @param t the start of the window
   * @param sampled the best cost the checks sampled at the start of the window
   * @return the best cost printed at t, or {@code sampled} when LCG improved on nothing since t
   */
  private long lcgCostAt(long t, long sampled) {
    synchronized (lcgImprovements) {
      return costAt(lcgImprovements, t, sampled);
    }
  }

  /**
   * The best cost at a time {@code t}, from the improvements made since.
   *
   * @param improvements the time of each improvement and the best cost before it, in time order
   * @param t the time
   * @param sampled the best cost sampled at or after t
   * @return the best cost before the first improvement after t, or {@code sampled} if there is none
   */
  static long costAt(Iterable<long[]> improvements, long t, long sampled) {
    for (long[] improvement : improvements) {
      if (improvement[0] > t) {
        return Math.max(improvement[1], sampled);
      }
    }
    return sampled;
  }

  // the share of the gap a bound raise must close to keep a slow LCG (lcg-slow-bound-gain): on
  // rect-euler (MiniZinc Challenge 2026) LCG raises the bound in bursts of steps of a few units: at
  // the share 0.005 of lcg-slow-gain it gave way with the bound at 3,887 and ended at 8,471 in 600
  // s,
  // at 0.0005 it kept going to a bound of 5,340 and ended at 8,029
  private double lcgBoundGain;
  // the conflicts per second below which LCG gives way before the regular check (lcg-hopeless-rate)
  private double lcgHopelessRate;
  // when the regular check of LCG's speed starts (CdclSolver.now of the LCG solver)
  private long lcgRegularCheck;
  // set when LCG gave way at the early check, for the statistics
  private volatile boolean lcgHopeless;
  // whether -debug printed the first regular check of LCG's speed
  private boolean lcgCheckPrinted;

  /**
   * The early check of LCG's speed, from a share lcg-hopeless-at (2 %) of the time limit until the
   * regular check: LCG making fewer than lcg-hopeless-rate (1) conflicts per second gives way, with
   * or without a solution (fixed search only without one). On the giant-tour CVRP model of the
   * MiniZinc Challenge 2015 (CVRPLIB X-n110-k13, 327 nodes) each LCG dive takes seconds, mostly in
   * the explanations of the elements {@code a[successor[i]]}: 4 conflicts in 12 s, and its first
   * solution at 21 to 57 s, while free search without learning finds one 8 s after it starts and
   * then improves on it with route neighbourhoods.
   *
   * @return true when LCG was stopped
   */
  private boolean hopelessLcg(LcgSolver solver, long now, boolean unsolvedOnly) {
    if (RucopTrace.SLOW_LCG) {
      RucopTrace.line(
          "%% SLOWCHK now="
              + now
              + " start="
              + lcgStart
              + " conflicts="
              + solver.sat().conflicts
              + " decisions="
              + solver.sat().decisions
              + " work="
              + solver.sat().work()
              + " calls="
              + store.numberConsistencyCalls);
    }
    if (solver.sat().conflicts >= lcgHopelessRate * (now - lcgStart) / 1e9
        || (solutionFound && unsolvedOnly)
        || tooLateForFreeSearch(solver)
        || keptForCores(now)
        || coresFound(solver)
        || maxSat != null) {
      // a MaxSAT model is proved by the core-guided phase, which starts after a share of the time:
      // LCG on Security-CPS test61 (MaxSAT Evaluation 2021) made no conflict in its first second,
      // in long dives over 36,000 variables, and proves the optimum in 7 s when kept; the regular
      // check still applies
      return false;
    }
    lcgHopeless = true;
    lcgSlowUnsolved = !solutionFound;
    lcgSlow = true;
    if (!unsolvedOnly) {
      sliceInsteadOfHandOver();
    }
    solver.stop();
    return true;
  }

  // set when a slow LCG search of an optimisation model with a solution stops for a slice of free
  // search without learning, after which it gets the proof back (lcg-cop-slices)
  private volatile boolean lcgCopSliceDue;
  // the slices of free search without learning that an optimisation search alternated with LCG
  private int lcgCopSlices;
  // set while the free search of the slices of alternateOptimisationWithoutLearning is built
  private boolean copSlicing;

  /**
   * Turns the hand-over of a slow LCG search that has a solution into slices (lcg-cop-slices=1):
   * free search without learning runs while it improves the best solution, and LCG gets the search
   * back, under the best cost, once a slice of free search ends without a better one.
   */
  private void sliceInsteadOfHandOver() {
    if (solutionFound && "1".equals(options.freeConfig("lcg-cop-slices", "0"))) {
      lcgSlow = false;
      lcgCopSliceDue = true;
    }
  }

  /**
   * Runs the free search of the slices to the end of the time limit, in a store level of its own
   * lent by the solver, after a turn of LCG made no progress.
   */
  private boolean continueOptimisationAlone(FreeSearch sliceSearch, LcgSolver solver) {
    int root = store.level;
    store.setLevel(root + 1);
    Runnable giveBack = solver.lend();
    try {
      for (IntVar[][] clause : this.sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      long left = options.getRemainingTimeOut();
      // under the virtual clock the rest of LCG's time, which counts work, not the wall clock
      long virtualLeft = Math.max(1, (solver.sat().deadline() - solver.sat().now()) / 1_000_000L);
      freeSearchStatus =
          sliceSearch.resume(sliceDeadline(left), FreeSearch.VIRTUAL_CLOCK ? virtualLeft : 0);
    } finally {
      store.removeLevel(root + 1);
      store.setLevel(root);
      giveBack.run();
    }
    if (freeSearchStatus == FreeSearch.Status.OPTIMAL
        || freeSearchStatus == FreeSearch.Status.UNSATISFIABLE) {
      lcgStatus = CdclSolver.SAT;
    }
    return numberSolutions > 0;
  }

  /**
   * Alternates free search without learning with LCG on an optimisation model, after LCG gave way
   * as slow with a solution ({@link #sliceInsteadOfHandOver}). A slice of free search lasts as long
   * as LCG ran before it; while a slice finds a better solution the next one is free search again,
   * and after a slice without one LCG goes on under the best cost for twice its earlier time. Both
   * shares double after each turn of LCG. XCSP 2025 Coprime-20: LCG gives way at 4.7 s, free search
   * finds the optimum 139 at 31 s but cannot prove it, while LCG under the bound 139 proves it in
   * 69 s.
   *
   * @param cost the cost variable
   * @return whether a solution was found
   */
  private boolean alternateOptimisationWithoutLearning(IntVar cost) {
    lcgCopSliceDue = false;
    LcgSolver solver = lcg;
    CdclSolver sat = solver.sat();
    long end = sat.deadline();
    long lcgShare = Math.max(1, sat.now() - lcgStart);
    // each turn lasts at least a share of the time limit (lcg-cop-turn): short turns rebuild the
    // store for free search and restart LCG's schedule too often
    double turn = Double.parseDouble(options.freeConfig("lcg-cop-turn", "0"));
    long cpMillis =
        Math.max(Math.max(1000, lcgShare / 1_000_000L), (long) (turn * options.getTimeOut()));
    boolean productive = "1".equals(options.freeConfig("lcg-cop-productive", "1"));
    boolean equalTurns = "1".equals(options.freeConfig("lcg-cop-equal", "0"));
    boolean hint = !"0".equals(options.freeConfig("lcg-cop-hint", "1"));
    if (hint) {
      // the neighbourhoods start from LCG's best solution, as after a hand-over for good: without
      // it they waited for a better solution of free search's own, and unit-commitment 2023 L12
      // stayed at 790M (1.48M after a hand-over)
      hintFrom(solver);
    }
    freeSearchBuildOnly = true;
    copSlicing = true;
    try {
      executeFreeSearch(cost);
    } finally {
      freeSearchBuildOnly = false;
      copSlicing = false;
    }
    FreeSearch sliceSearch = freeSearch;
    solver.setSharedBound(bestPrintedCost::get);
    solver.onSolution(
        () -> {
          if (cost.value() < bestPrintedCost.get()) {
            printSolution();
          }
        });
    while (true) {
      lcgCopSlices++;
      int before = bestPrintedCost.get();
      if (options.debug()) {
        IO.println(
            "%% LCG stopped after "
                + sat.conflicts
                + " conflicts; "
                + cpMillis
                + " ms of free search without learning");
      }
      int root = store.level;
      store.setLevel(root + 1);
      Runnable giveBack = solver.lend();
      try {
        for (IntVar[][] clause : this.sat.collectedClauses()) {
          store.impose(new BoolClause(clause[0], clause[1]));
        }
        freeSearchStatus =
            sliceSearch.resume(sliceDeadline(cpMillis), FreeSearch.VIRTUAL_CLOCK ? cpMillis : 0);
      } finally {
        store.removeLevel(root + 1);
        store.setLevel(root);
        giveBack.run();
      }
      if (freeSearchStatus == FreeSearch.Status.OPTIMAL
          || freeSearchStatus == FreeSearch.Status.UNSATISFIABLE) {
        lcgStatus = CdclSolver.SAT;
        return numberSolutions > 0;
      }
      if (options.getTimeOut() > 0 && options.getRemainingTimeOut() <= 0) {
        return numberSolutions > 0;
      }
      if (bestPrintedCost.get() < before) {
        // free search still improves: another slice of it
        continue;
      }
      if (equalTurns) {
        // LCG gets as long as the slice of free search that found nothing better
        lcgShare = cpMillis * 1_000_000L;
      } else {
        lcgShare *= 2;
      }
      cpMillis *= 2;
      if (options.debug()) {
        IO.println("%% LCG goes on under the bound " + bestPrintedCost.get());
      }
      solver.unstop();
      long raisedBefore = lcgBoundRaised;
      int bestBefore = bestPrintedCost.get();
      sat.setDeadline(end - sat.now() > lcgShare ? sat.now() + lcgShare : end);
      try {
        lcgStatus = solver.minimize(cost);
      } finally {
        sat.setDeadline(end);
      }
      if (lcgStatus != CdclSolver.UNKNOWN) {
        // no better solution than the best printed one: it is optimal
        lcgStatus = CdclSolver.SAT;
        return numberSolutions > 0;
      }
      if (sat.now() >= end) {
        return numberSolutions > 0;
      }
      if (hint && freeLns != null && bestPrintedCost.get() < bestBefore) {
        // LCG's turn found a better solution: the neighbourhoods go on from it
        hintFrom(solver);
        freeLns.solution(lcgHinted, lcgHint);
      }
      if (productive && lcgBoundRaised == raisedBefore && bestPrintedCost.get() >= bestBefore) {
        // a turn of LCG that neither raised the bound nor improved the best solution: free search
        // without learning to the end
        if (options.debug()) {
          IO.println("%% LCG turn without progress; free search without learning to the end");
        }
        lcgSlow = true;
        return continueOptimisationAlone(sliceSearch, solver);
      }
    }
  }

  /**
   * Whether the bounds LCG raised during the last window closed at least the share {@code gain} of
   * the gap between the bound at the start of the window and the best cost. On the giant-tour CVRP
   * model of the MiniZinc Challenge 2015 (CVRPLIB X-n110-k13) LCG makes about 3 conflicts/s and
   * raised the bound from 4 to 5 at 54 s against a best cost of 59,211: a raise of any size kept it
   * until 104 s of 600, while free search without learning, with neighbourhoods, improves the cost
   * by a fifth in that time.
   *
   * @param now the time of the check (CdclSolver.now of the LCG solver)
   * @param window the length of the window, in nanoseconds
   * @param gain the share of the gap the bound must close over the window
   * @param cost the best cost printed now
   * @return true if the bound rose by enough during the window
   */
  private boolean boundGained(long now, long window, double gain, long cost) {
    long before = lcgStartBound;
    long after = lcgStartBound;
    synchronized (lcgBounds) {
      for (long[] b : lcgBounds) {
        if (b[0] <= now - window) {
          before = b[1];
        }
        after = b[1];
      }
    }
    return boundClosesGap(before, after, gain, cost);
  }

  /**
   * Whether LCG raised the bound on the objective, since its speed check started, by nearly all of
   * the gap to the best cost (lcg-opt-closed, 0.95; above 1 turns it off). A fast LCG whose
   * learning cuts the tree little then keeps the search: its core-guided phase is close to the
   * proof, which search without learning does not make. With -f, MiniZinc Challenge 2025 hitori
   * h14-1 gave way at the check (bound 578 of 1468 to 572 closed, 99 %) and was not proved in 600 s
   * on 3 seeds, and is proved in 110 to 128 s with LCG kept; FBDk07 (77 %), hitori h20-2 (94 %) and
   * the 2017 community-detection instances (no raise) still give way.
   *
   * @param cost the best cost printed
   * @return true if the bound closed at least the share of the gap
   */
  private boolean boundNearlyClosed(long cost) {
    double share = Double.parseDouble(options.freeConfig("lcg-opt-closed", "0.95"));
    long bound = lcgStartBound;
    synchronized (lcgBounds) {
      if (!lcgBounds.isEmpty()) {
        bound = lcgBounds.peekLast()[1];
      }
    }
    return closesShare(lcgStartBound, bound, cost, share);
  }

  /**
   * Whether the bound {@code bound}, raised from {@code start}, closed at least the share {@code
   * share} of the gap from {@code start} to the best cost {@code cost}.
   *
   * @param start the bound when the search started
   * @param bound the bound now
   * @param cost the best cost ({@code Integer.MAX_VALUE} when there is none)
   * @param share the share of the gap
   * @return true if the bound closed that share of the gap
   */
  static boolean closesShare(long start, long bound, long cost, double share) {
    return cost != Integer.MAX_VALUE
        && cost > start
        && bound > start
        && bound - start >= share * (cost - start);
  }

  /**
   * Whether raising the bound from {@code before} to {@code after} closes at least the share {@code
   * gain} of the gap to the best cost {@code cost} ({@code Integer.MAX_VALUE} when there is none,
   * when any raise counts).
   *
   * @param before the bound at the start of the window
   * @param after the bound now
   * @param gain the share of the gap
   * @param cost the best cost printed now
   * @return true if the raise is large enough
   */
  static boolean boundClosesGap(long before, long after, double gain, long cost) {
    if (after <= before) {
      return false;
    }
    return cost == Integer.MAX_VALUE || after - before >= gain * (cost - before);
  }

  /**
   * The number of squares x * x among the terms of the objective: the variables that the linear
   * constraints over the cost variable tie to it, followed through up to {@link
   * #SQUARE_SEARCH_DEPTH} such constraints (an objective w1 * norm + w2 * violations with norm a
   * sum of squares counts the squares of norm; a long sum whose declared bound reaches beyond
   * JaCoP's range is posted as a tree of partial sums, four levels deep on XCSP 2023 GBACP-UD01). A
   * sum of squared deviations is a balancing objective (balanced academic curricula, nurse
   * workloads, low autocorrelation): under LCG its bound literals say little about which value of a
   * decision raises the cost, while free search without learning chooses each value by its bound on
   * the objective ({@code value-impact}).
   *
   * @param costVar the cost variable
   * @return the number of squared terms, 0 for none
   */
  int squaredObjectiveTerms(Var costVar) {
    if (squaredTerms < 0) {
      squaredTerms = countSquaredObjectiveTerms(costVar);
    }
    return squaredTerms;
  }

  // the linear constraints followed from the cost variable to its squared terms: three missed the
  // 333 squares of XCSP 2023 GBACP-UD01, whose objective is a tree of partial sums
  private static final int SQUARE_SEARCH_DEPTH = 8;

  // the squares among the objective's terms, -1 before they are counted
  private int squaredTerms = -1;

  private int countSquaredObjectiveTerms(Var costVar) {
    Set<Var> squares = Collections.newSetFromMap(new IdentityHashMap<>());
    List<Constraint> linear = new ArrayList<>();
    for (Constraint c : store.getConstraints()) {
      Var square = squareOf(c);
      if (square != null) {
        squares.add(square);
      } else if (c instanceof LinearInt
          || c instanceof SumWeight
          || c instanceof SumInt
          || c instanceof XplusYeqZ) {
        linear.add(c);
      }
    }
    if (squares.isEmpty()) {
      return 0;
    }
    Set<Var> reached = Collections.newSetFromMap(new IdentityHashMap<>());
    reached.add(costVar);
    Set<Constraint> used = Collections.newSetFromMap(new IdentityHashMap<>());
    Set<Var> frontier = Set.of(costVar);
    for (int depth = 0; depth < SQUARE_SEARCH_DEPTH && !frontier.isEmpty(); depth++) {
      frontier = linearStep(frontier, linear, used, reached, squares);
    }
    return (int) reached.stream().filter(squares::contains).count();
  }

  // z of z = x * x or z = x ^ 2 with x not fixed, null for any other constraint
  private static Var squareOf(Constraint c) {
    if (c instanceof XmulYeqZ m && m.x() == m.y() && !m.x().singleton()) {
      return m.z();
    }
    if (c instanceof XexpYeqZ e && e.y().singleton(2) && !e.x().singleton()) {
      return e.z();
    }
    return null;
  }

  // one step from the frontier through the linear constraints not used yet: the variables reached
  // for the first time that are not squares, whose terms are followed in the next step
  private static Set<Var> linearStep(
      Set<Var> frontier,
      List<Constraint> linear,
      Set<Constraint> used,
      Set<Var> reached,
      Set<Var> squares) {
    Set<Var> next = Collections.newSetFromMap(new IdentityHashMap<>());
    for (Constraint c : linear) {
      Set<Var> args = c.arguments();
      if (!used.contains(c) && args.stream().anyMatch(frontier::contains)) {
        used.add(c);
        for (Var v : args) {
          if (reached.add(v) && !squares.contains(v)) {
            next.add(v);
          }
        }
      }
    }
    return next;
  }

  /**
   * The rate in conflicts per second below which LCG free search counts as slow: lcg-slow-rate, or
   * lcg-slow-literal conflicts per second for each literal of an average learnt clause when that is
   * more. A conflict whose learnt clause has hundreds of literals prunes little of the search, so
   * LCG pays for learning that branch and bound without it does not need, and runs fewer
   * neighbourhoods. On the CSPLib TTPPV instances (traveling tournament with predefined venues,
   * circ14 and circ20) LCG learns clauses of 210 to 450 literals at 490 to 990 conflicts per
   * second, the sum of 400 travel bounds behind each objective conflict; free search without
   * learning runs three times as many neighbourhoods (sum of the best objectives at 600 s 12,816 to
   * 12,526; CP-SAT 12,428).
   *
   * @param conflicts the conflicts of LCG so far
   * @param learntLiterals the literals of the clauses it learnt
   * @param rate lcg-slow-rate
   * @param perLiteral lcg-slow-literal, 0 = off
   * @return the slow rate in conflicts per second
   */
  static double slowRate(long conflicts, long learntLiterals, double rate, double perLiteral) {
    if (perLiteral <= 0 || conflicts == 0) {
      return rate;
    }
    return Math.max(rate, perLiteral * learntLiterals / conflicts);
  }

  /**
   * Whether LCG free search, slow (under lcg-slow-rate conflicts per second) and still without a
   * solution, has had the share lcg-slow-unsolved-late of the time limit (default 0.2; 0 = off): it
   * then gives way to free search without learning however many conflicts it makes. On
   * GolombRuler-a3-32 (XCSP 2026: 32 marks within 1500) the explanations of all-different have
   * about 900 atoms, LCG makes 37 conflicts/s, a little over lcg-slow-unsolved, and found no ruler
   * in 600 s; free search without learning finds one in 3 s.
   *
   * @param now the time of the check (CdclSolver.now of the LCG solver)
   * @return true if LCG should give way now
   */
  private boolean unsolvedLate(long now) {
    double late = Double.parseDouble(options.freeConfig("lcg-slow-unsolved-late", "0.5"));
    return late > 0 && now - lcgStart >= late * options.getTimeOut() * 1_000_000L;
  }

  /**
   * Whether a slow LCG free search still makes progress that free search without learning would
   * lose: it raised the bound during the last window (free search without learning never raises
   * it), or its best cost fell over the window by at least the share {@code gain} of itself. On
   * ma-path-finding a dive assigns thousands of literals for one conflict (about 14 conflicts/s on
   * 650,000 variables) while core-guided search raises the bound up to the optimum, which free
   * search without learning never proves. On unit-commitment LCG improves its best solution by
   * under 0.5 % per 30 s, and free search without learning ends 30 to 60 % lower.
   *
   * @param now the time of the check (CdclSolver.now of the LCG solver)
   * @param window the length of the window, in nanoseconds
   * @param gain the share of the cost the best cost must fall by over the window
   * @param boundRaised when LCG last raised the bound, or {@code Long.MIN_VALUE} if never
   * @param before the best cost printed at the start of the window ({@code Integer.MAX_VALUE} if
   *     none)
   * @param after the best cost printed now
   * @return true if LCG should go on
   */
  static boolean stillProgressing(
      long now, long window, double gain, long boundRaised, long before, long after) {
    if (boundRaised != Long.MIN_VALUE && now - boundRaised < window) {
      return true;
    }
    if (before == Integer.MAX_VALUE || after == Integer.MAX_VALUE) {
      // the first solution came during the window: no gain to measure yet
      return before != after;
    }
    return before - after >= gain * Math.abs((double) before);
  }

  /**
   * Goes on with free search without learning after LCG free search was stopped as too slow. The
   * store is back at the root, with what the solver fixed there. Free search starts from the best
   * solution of LCG, with its values first, and must improve on it.
   */
  private boolean continueWithoutLcg(Var costVar) {
    if (enumHandOverDue) {
      return enumerateWithoutLcg();
    }
    // in a method of its own: a local of this frame would keep the solver during free search
    releaseSlowLcg();
    // the clauses go to the store once the solver is gone: on rcpsp-wet-diverse j90_48_4 posting
    // its 3.5 million clauses next to it filled 6 GB
    postCollectedClauses();
    return executeFreeSearch(costVar) || numberSolutions > 0;
  }

  // -a and -n N of a satisfaction model: LCG gives way to search without learning after this many
  // solutions when it made fewer than ENUM_CP_CONFLICTS conflicts a solution (0: never)
  private static final int ENUM_CP_AFTER = Integer.getInteger("org.jacop.fz.lcgEnumCp", 1000);

  private static final double ENUM_CP_CONFLICTS =
      Double.parseDouble(System.getProperty("org.jacop.fz.lcgEnumCpConflicts", "1"));

  // the values of the enumerated variables in the solutions LCG printed, until it decides
  // whether to give way (null: it keeps the search)
  private int[][] enumRecorded;
  private IntVar[] enumRecordedVars;
  private int enumRecordedCount;
  private boolean enumHandOverDue;

  /**
   * Makes the solutions LCG prints under -a and -n N of a satisfaction model be kept ({@link
   * #recordEnumerated}), as LCG is set to enumerate them, when the search without learning can take
   * the enumeration over: the annotation's search or free search, and no set variable printed. An
   * annotation with an LDS or credit exploration does not take it over: LCG enumerates every
   * solution whatever its exploration, and the annotation's search would cut the rest short.
   */
  private void recordEnumeration() {
    if (lcg != null
        && ENUM_CP_AFTER > 0
        && (options.freeSearch() || fixedLabel != null && (si == null || annotationExploresAll()))
        && printedVariables().stream().noneMatch(SetVar.class::isInstance)) {
      enumRecordedVars =
          printedVariables().stream()
              .filter(v -> !v.singleton())
              .map(IntVar.class::cast)
              .toArray(IntVar[]::new);
      enumRecorded = new int[ENUM_CP_AFTER][];
      enumRecordedCount = 0;
      LcgSolver solver = lcg;
      lcg.onBlocked(() -> recordEnumerated(solver));
    }
  }

  /**
   * Keeps the values of the enumerated variables of a solution LCG printed, and after {@link
   * #ENUM_CP_AFTER} of them stops LCG when it found them with fewer than {@link #ENUM_CP_CONFLICTS}
   * conflicts each ({@link #enumerateWithoutLcg}).
   */
  private void recordEnumerated(LcgSolver solver) {
    if (enumRecorded == null) {
      return;
    }
    int[] values = new int[enumRecordedVars.length];
    for (int i = 0; i < values.length; i++) {
      values[i] = enumRecordedVars[i].value();
    }
    if (enumRecordedCount == enumRecorded.length) {
      // LCG goes on until it sees the stop: the solutions it prints meanwhile are kept too
      enumRecorded = Arrays.copyOf(enumRecorded, 2 * enumRecordedCount);
    }
    enumRecorded[enumRecordedCount++] = values;
    if (enumHandOverDue || enumRecordedCount < ENUM_CP_AFTER) {
      return;
    }
    if (lcgSatSlices == 0 && solver.sat().conflicts < ENUM_CP_CONFLICTS * enumRecordedCount) {
      // LCG gives way as slow LCG does (continueWithoutLcg, continueFixedWithoutLcg)
      enumHandOverDue = true;
      lcgSlow = true;
      solver.sat().interrupt();
    } else {
      enumRecorded = null;
    }
  }

  /**
   * Goes on with the enumeration of the solutions of a satisfaction model (-a, -n N) without
   * learning once LCG found the first ones with almost no conflicts. Each solution costs LCG a
   * blocking clause and a descent that pushes the literals of the earlier solutions again, so on
   * models with many solutions and few conflicts the search without learning prints them several
   * times faster: on the 53 satisfaction instances of the wide set at 240 s, slow_convergence,
   * monomatch and gcc-benchmark printed 5 to 8 times more solutions without learning, and a model
   * with n solutions without conflicts took LCG time quadratic in n. The solutions LCG printed are
   * nogoods of the search without learning (reduced nld-nogoods, Lecoutre et al. 2007), so none is
   * printed twice.
   *
   * @return whether a solution was found
   */
  private boolean enumerateWithoutLcg() {
    enumHandOverDue = false;
    RestartNoGoods printed =
        new RestartNoGoods(store, enumRecordedCount + 1, Math.max(1, enumRecordedVars.length));
    if (options.getStatistics()) {
      // the solutions LCG printed before search without learning enumerated the rest
      FzConsole.println("%%%mzn-stat: lcgEnumHandedOver=" + enumRecordedCount);
    }
    if (options.debug()) {
      FzConsole.println(
          "%% LCG printed "
              + enumRecordedCount
              + " solutions with "
              + lcg.sat().conflicts
              + " conflicts; search without learning enumerates the rest");
    }
    slowLcg = SlowLcg.of(lcg);
    lcg.release();
    lcg = null;
    // LCG's blocking clauses printed each output once; the search without learning prints an output
    // once through distinctOutputs, as without LCG, or through free search's own distinctOn
    printsDistinct = false;
    postCollectedClauses();
    for (int k = 0; k < enumRecordedCount; k++) {
      printed.add(enumRecordedVars, enumRecorded[k], enumRecordedVars.length);
    }
    enumRecorded = null;
    store.impose(printed);
    try {
      printed.reattach();
    } catch (FailException _) {
      // every solution was printed
      lcgStatus = CdclSolver.UNSAT;
      return true;
    }
    if (options.freeSearch()) {
      return executeFreeSearch(null) || numberSolutions > 0;
    }
    if (restartCalculator != null) {
      return executeRestartSearch(fixedLabel, fixedSelect, null, fixedSolveType)
          || numberSolutions > 0;
    }
    return executeNonRestartSearch(fixedLabel, fixedSelect, null, fixedSolveType)
        || numberSolutions > 0;
  }

  /** Keeps the best solution of an LCG solver as the hint of free search without learning. */
  private void hintFrom(LcgSolver solver) {
    List<IntVar> hinted = new ArrayList<>();
    List<Integer> values = new ArrayList<>();
    for (IntVar x : hintedVariables()) {
      if (solver.hasValue(x)) {
        hinted.add(x);
        values.add(solver.value(x));
      }
    }
    lcgHinted = hinted.toArray(new IntVar[0]);
    lcgHint = values.stream().mapToInt(Integer::intValue).toArray();
  }

  /**
   * Keeps what free search needs of the LCG solver that gave way, its best solution as a hint among
   * it, and hands its constraints back to the store.
   */
  private void releaseSlowLcg() {
    LcgSolver stopped = lcg;
    lcg = null;
    slowLcg = SlowLcg.of(stopped);
    if (numberSolutions > 0) {
      hintFrom(stopped);
    }
    // after reading the solution: reading numbers the variables for the trail again
    stopped.release();
    if (options.debug()) {
      IO.println(
          "%% LCG stopped after "
              + slowLcg.sat().conflicts
              + " conflicts in "
              + String.format(Locale.ROOT, "%.1f", (slowLcg.sat().now() - lcgStart) / 1e9)
              + " s; free search without learning");
    }
  }

  // the search of the annotation, for fixed search when LCG gives way to it
  private DepthFirstSearch<T> fixedLabel;
  private SelectChoicePoint<T> fixedSelect;
  private String fixedSolveType;

  /**
   * Goes on with the search of the annotation without learning after LCG fixed search gave way
   * without a solution ({@link #slowLcgCheck}). On ihtc-2024-marte i14 (MiniZinc Challenge 2025)
   * LCG fixed search makes about 10 conflicts/s and found no solution in 1200 s; the annotation's
   * search without learning finds one in under 30 s, as Gecode's does.
   *
   * @param costVar the cost variable, or null
   * @return whether a solution was found
   */
  private boolean continueFixedWithoutLcg(Var costVar) {
    if (enumHandOverDue) {
      return enumerateWithoutLcg();
    }
    if (fixedFirstOutcome == 3
        && numberSolutions > 0
        && costVar instanceof IntVar cost
        && restartCalculator == null
        && Double.parseDouble(options.freeConfig("fixed-first-stall", "2")) > 0) {
      return fixedFirstUntilStall(cost);
    }
    slowLcg = SlowLcg.of(lcg);
    lcg.release();
    lcg = null;
    printsDistinct = false;
    postCollectedClauses();
    if (options.debug()) {
      IO.println(
          "%% LCG stopped after "
              + slowLcg.sat().conflicts
              + " conflicts without a solution; the annotation's search without learning");
    }
    if (restartCalculator != null) {
      return executeRestartSearch(fixedLabel, fixedSelect, costVar, fixedSolveType);
    }
    if (numberSolutions > 0 && costVar instanceof IntVar cost) {
      // LCG gave way after the search without learning that ran first (fixedSearchFirst): the
      // annotation's search goes on from the root under the best cost printed
      int best = bestPrintedCost.get();
      if (best == Integer.MIN_VALUE || best - 1 < cost.min()) {
        // nothing better is left
        return true;
      }
      if (best - 1 < cost.max()) {
        cost.domain.inMax(store.level, cost, best - 1);
      }
      // the solutions printed before count: the search may find no better one
      executeNonRestartSearch(fixedLabel, fixedSelect, costVar, fixedSolveType);
      return true;
    }
    return executeNonRestartSearch(fixedLabel, fixedSelect, costVar, fixedSolveType);
  }

  /**
   * Runs the annotation's search without learning under the best cost after LCG gave way to it
   * ({@link #fixedFirstCheck}), in a store level lent by the solver, until it goes
   * fixed-first-stall (2) times as long as it had run, from the start of the search, without a
   * better solution, and at least fixed-first-stall-min ms (10,000); LCG then goes on under the
   * best cost to the end. The search without learning finds the same solutions faster at first, but
   * some models need learning further on: at 600 s it stayed at -514 on cgt 5 h27 (MiniZinc
   * Challenge 2025, LCG alone -55,276), at 2873 from 14 s on nside EASY_200_50 (2019, LCG proves
   * 2916 in 27 s) and at 109 on median-string p1_15_20-1 (2019, LCG 106), while on city-position
   * (2017) it improves until its proof and on liner-sf-repositioning tp7_4 (2019) proved the
   * optimum at 52 s after 28 s without a better solution, which LCG alone did not in 600 s.
   *
   * @param cost the cost variable
   * @return whether a solution was found
   */
  private boolean fixedFirstUntilStall(IntVar cost) {
    LcgSolver solver = lcg;
    int best = bestPrintedCost.get();
    if (best == Integer.MIN_VALUE || best - 1 < cost.min()) {
      // nothing better is left
      lcgStatus = CdclSolver.SAT;
      return true;
    }
    double factor = Double.parseDouble(options.freeConfig("fixed-first-stall", "2"));
    long minimum = Long.parseLong(options.freeConfig("fixed-first-stall-min", "10000"));
    long start = fixedFirstStart;
    long[] last = {System.currentTimeMillis()};
    int[] seen = {best};
    boolean[] stalled = {false};
    DepthFirstSearch<T> annotation = fixedLabel;
    List<DepthFirstSearch<?>> searches = new ArrayList<>();
    collectSearches(annotation, Collections.newSetFromMap(new IdentityHashMap<>()), searches);
    ConsistencyListener[] previous = new ConsistencyListener[searches.size()];
    for (int k = 0; k < previous.length; k++) {
      DepthFirstSearch<?> search = searches.get(k);
      ConsistencyListener before = search.getConsistencyListener();
      previous[k] = before;
      search.setConsistencyListener(
          new ConsistencyListener() {
            @Override
            public boolean executeAfterConsistency(boolean consistent) {
              boolean c = before == null ? consistent : before.executeAfterConsistency(consistent);
              if (!stalled[0]) {
                long now = System.currentTimeMillis();
                int b = bestPrintedCost.get();
                if (b < seen[0]) {
                  seen[0] = b;
                  last[0] = now;
                } else if (now - last[0] > Math.max(minimum, (long) (factor * (last[0] - start)))) {
                  stalled[0] = true;
                  setLabelTimeOut(annotation, 0);
                }
              }
              return c;
            }

            @Override
            public void setChildrenListeners(ConsistencyListener[] children) {
              // no children
            }

            @Override
            public void setChildrenListeners(ConsistencyListener child) {
              // no children
            }
          });
    }
    if (options.debug()) {
      IO.println("%% the annotation's search without learning under " + best + " until it stalls");
    }
    int root = store.level;
    store.setLevel(root + 1);
    Runnable giveBack = solver.lend();
    boolean complete;
    boolean exhausted;
    try {
      for (IntVar[][] clause : this.sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      if (best - 1 < cost.max()) {
        cost.domain.inMax(store.level, cost, best - 1);
      }
      executeNonRestartSearch(annotation, fixedSelect, cost, fixedSolveType);
      // an LDS or credit search that ended explored only a part of the tree under the best cost
      exhausted = !labelTimedOut(annotation);
      complete = exhausted && annotationExploresAll();
    } catch (FailException _) {
      // the clauses and the bound leave no better solution
      complete = true;
      exhausted = true;
    } finally {
      for (int k = 0; k < previous.length; k++) {
        searches.get(k).setConsistencyListener(previous[k]);
      }
      store.removeLevel(root + 1);
      store.setLevel(root);
      giveBack.run();
    }
    if (complete) {
      // the search without learning explored the whole tree under the best cost
      lcgStatus = CdclSolver.SAT;
      return true;
    }
    if (!exhausted && (!stalled[0] || options.getRemainingTimeOut() <= 0)) {
      return true;
    }
    fixedFirstOutcome = 4;
    if (options.debug()) {
      IO.println(
          "%% search without learning stalled at " + bestPrintedCost.get() + "; LCG goes on");
    }
    lcgSlow = false;
    solver.unstop();
    int status = solver.minimize(cost);
    // no better solution than the best printed one: it is optimal
    lcgStatus = status == CdclSolver.UNKNOWN ? CdclSolver.UNKNOWN : CdclSolver.SAT;
    return true;
  }

  private static void collectSearches(
      DepthFirstSearch<?> label, Set<Search<?>> seen, List<DepthFirstSearch<?>> searches) {
    if (!seen.add(label)) {
      return;
    }
    searches.add(label);
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d) {
        collectSearches(d, seen, searches);
      }
    }
  }

  /**
   * The searches a search runs below its nodes: its child searches and, for a priority search, the
   * searches it chooses from (with the searches that link them back to it), which are not among its
   * child searches.
   */
  private static List<Search<? extends Var>> subSearches(DepthFirstSearch<?> label) {
    List<Search<? extends Var>> subs = new ArrayList<>();
    if (label instanceof PrioritySearch<?> priority) {
      subs.addAll(priority.getSearchSeq());
    }
    if (label.childSearches != null) {
      subs.addAll(Arrays.asList(label.childSearches));
    }
    return subs;
  }

  // the time the annotation's search without learning ran before LCG (fixedSearchFirst), in
  // milliseconds (0 = it did not run), and the best cost it found
  private long fixedFirstMillis;
  private int fixedFirstCost = Integer.MAX_VALUE;
  // the best cost of LCG's own solutions, printed or not: LCG that reached the first search's best
  // cost goes on (open-stacks problem_15_15: the first search found the optimum 7 at once, and LCG,
  // which proves it in 7 s, gave way to a proof of 14 s)
  // the nodes of that search
  private long fixedFirstNodes;
  // when that search started, by System.currentTimeMillis()
  private long fixedFirstStart;

  private volatile int fixedFirstLcgBest = Integer.MAX_VALUE;
  // the outcome of fixedSearchFirst, for the statistics: 0 not run, 1 it decided the model, 2 LCG
  // kept, 3 LCG gave way to it
  private int fixedFirstOutcome;

  private void printFixedFirstStatistics() {
    if (fixedFirstOutcome > 0 && options.getStatistics()) {
      // the annotation's search without learning before LCG: it decided the model, LCG went on, or
      // LCG gave way to it
      IO.println(
          "%%%mzn-stat: fixedFirst="
              + switch (fixedFirstOutcome) {
                case 1 -> "decided";
                case 2 -> "lcg";
                case 4 -> "cp-lcg";
                default -> "cp";
              });
    }
  }

  /**
   * Runs the annotation's depth-first search without learning before LCG fixed search on an
   * optimisation model, for the share fixed-first of the time (default 0.005; 0 = off). LCG then
   * searches as it would have from the start, printing only solutions better than the best one
   * printed, and gets fixed-first-lcg (3) times as much time to reach that cost, at least a second
   * ({@link #fixedFirstCheck}); when it does not, it gives way to the annotation's search without
   * learning, which goes on from the root under the best cost. Both searches take the decisions of
   * the annotation, so on a model where learning cuts little they find the same solutions one after
   * the other, and the one that finds them faster gets further in the same time. On city-position
   * (MiniZinc Challenge 2017, first_fail on 10 coordinates, an objective of 16 absolute
   * differences) LCG and the search without learning found the same 589 solutions, LCG in 232 s and
   * the search without learning in 14 s: LCG makes about 7,000 conflicts a second, each with about
   * 1,900 propagations of the order literals of domains of a million values, and backjumps one
   * level a conflict. JaCoP 4.10 proved city-5-05 in 52 s, and 5.0 not in 240 s.
   *
   * <p>It runs under -f too (fixed-first-free, default 1; 0 = only without -f): free search may
   * take the annotation's decisions, and on some models they find the optimum at once while LCG
   * with its own decisions improves the cost by one at a time. MiniZinc Challenge 2021 mapping
   * mesh_star_mpeg: LCG went from 788 down to 515 in 60 solutions over 15 to 85 s, and the
   * annotation's search finds 515 in about 100 nodes, after which LCG proves it at once (5.5 s).
   *
   * @param label the annotation's search
   * @param select its choice points
   * @param costVar the cost variable
   * @param solveType the kind of solve item, for the debug output
   * @return true if the search decided the model (an optimum or no solution proved)
   */
  private boolean fixedSearchFirst(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, Var costVar, String solveType) {
    double share = Double.parseDouble(options.freeConfig("fixed-first", "0.005"));
    if (share <= 0
        || options.freeSearch() && "0".equals(options.freeConfig("fixed-first-free", "1"))
        || options.getTimeOut() <= 0
        || options.portfolioWorker() != null
        || options.proof() != null
        || !(costVar instanceof IntVar)
        || restartCalculator != null
        || dictionary.onRestart != null
        || CdclSolver.VIRTUAL_CLOCK
        || label == null) {
      return false;
    }
    // at most fixed-first-max ms, default 1000: a slice that does not decide the model is paid by
    // every easy one (freepizza pizza6 at 600 s, a 3 s slice: 2.3 s to 5.4 s), and a second
    // measured the rates of city-position at 240 s
    long millis =
        Math.max(
            1,
            Math.min(
                (long) (share * options.getRemainingTimeOut()),
                Long.parseLong(options.freeConfig("fixed-first-max", "1000"))));
    setLabelTimeOut(label, millis);
    long start = System.nanoTime();
    int before = numberSolutions;
    long nodesBefore = labelNodes(label);
    fixedFirstStart = System.currentTimeMillis();
    // the clauses kept for the LCG solver, which the store does not hold, in a level of their own
    int root = store.level;
    store.setLevel(root + 1);
    try {
      for (IntVar[][] clause : sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      // under -f free search first may have printed solutions already: the slice only prints
      // better ones (labs 22 printed 1295 after 55)
      int best = bestPrintedCost.get();
      if (best < Integer.MAX_VALUE) {
        store.impose(new XlteqC((IntVar) costVar, best - 1));
        if (!store.consistency()) {
          fixedFirstOutcome = 2;
          return false;
        }
      }
      executeNonRestartSearch(label, select, costVar, solveType);
    } finally {
      store.removeLevel(root + 1);
      store.setLevel(root);
    }
    boolean stopped = labelTimedOut(label);
    if (!stopped && annotationExploresAll()) {
      fixedFirstOutcome = 1;
      return true;
    }
    // an LDS or credit search that ended explored only a part of the tree: LCG goes on as after
    // a slice stopped by its time limit
    resetLabelTimeOut(label);
    if (numberSolutions > before) {
      fixedFirstCost = bestPrintedCost.get();
      fixedFirstMillis = Math.max(1, (System.nanoTime() - start) / 1_000_000L);
      fixedFirstNodes = labelNodes(label) - nodesBefore;
    }
    if (options.debug()) {
      IO.println(
          "% fixed search first: "
              + (numberSolutions - before)
              + " solutions in "
              + (System.nanoTime() - start) / 1_000_000L
              + " ms, best "
              + (fixedFirstCost == Integer.MAX_VALUE ? "none" : fixedFirstCost));
    }
    return false;
  }

  /**
   * Whether the annotation's search explores the whole tree when it ends before its time limit: not
   * with the LDS or credit exploration of the search item or of one of its sub-searches.
   */
  private boolean annotationExploresAll() {
    return (si.exploration() == null || COMPLETE.equals(si.exploration())) && !heuristicSeqSearch;
  }

  /** The nodes of the annotation's searches: the label, its child searches and the final ones. */
  private long labelNodes(DepthFirstSearch<?> label) {
    Set<Search<?>> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    long nodes = labelNodes(label, seen);
    if (finalSearch != null) {
      for (DepthFirstSearch<T> s : finalSearch) {
        nodes += s == null ? 0 : labelNodes(s, seen);
      }
    }
    if (listSeqSearches != null) {
      for (Search<T> s : listSeqSearches) {
        nodes += s instanceof DepthFirstSearch<?> d ? labelNodes(d, seen) : 0;
      }
    }
    return nodes;
  }

  private static long labelNodes(DepthFirstSearch<?> label, Set<Search<?>> seen) {
    if (!seen.add(label)) {
      return 0;
    }
    long nodes = label.getNodes();
    if (label.childSearches != null) {
      for (Search<? extends Var> child : label.childSearches) {
        if (child instanceof DepthFirstSearch<?> d) {
          nodes += labelNodes(d, seen);
        }
      }
    }
    return nodes;
  }

  private static void setLabelTimeOut(DepthFirstSearch<?> label, long millis) {
    label.setTimeOutMilliseconds(millis);
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d) {
        setLabelTimeOut(d, millis);
      } else {
        child.setTimeOutMilliseconds(millis);
      }
    }
  }

  private static boolean labelTimedOut(DepthFirstSearch<?> label) {
    if (label.timeOutOccured) {
      return true;
    }
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d && labelTimedOut(d)) {
        return true;
      }
    }
    return false;
  }

  /** Clears the time-out of the annotation's search and gives it the time left. */
  private void resetLabelTimeOut(DepthFirstSearch<?> label) {
    clearTimeOut(label);
    setLabelTimeOut(label, Math.max(1, options.getRemainingTimeOut()));
  }

  private static void clearTimeOut(DepthFirstSearch<?> label) {
    label.timeOutOccured = false;
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d) {
        clearTimeOut(d);
      }
    }
  }

  /**
   * Starts the check of {@link #fixedSearchFirst}: once LCG has searched fixed-first-lcg times as
   * long as the search without learning ran first, at least a second, LCG gives way to that search
   * when it found no better solution.
   *
   * @param solver the LCG solver
   * @return the thread of the check
   */
  private Thread fixedFirstCheck(LcgSolver solver) {
    // LCG gets more time than the search without learning had, and at least a second: in its first
    // tenths of a second the JIT compiles its code (cargo challenge02 at 30 s, a first search of
    // 0.15 s: LCG found no better solution in as much time in one run of two, and then the
    // search without learning, which stays at its first solution, took over)
    long wait =
        Math.max(
            (long)
                (Double.parseDouble(options.freeConfig("fixed-first-lcg", "3")) * fixedFirstMillis),
            Long.parseLong(options.freeConfig("fixed-first-lcg-min", "1000")));
    int firstCost = fixedFirstCost;
    // LCG gives way only when it is much slower per node: at 240 s, the search without learning
    // ran 6.8 times as many nodes per second in its first second as LCG after it on city-5-06
    // (MZNC 2017), but 0.5 and 0.7 times on celar graph11 (2013) and mapping mesh_star_mpeg
    // (2021), where LCG, behind at first, proved the optimum (mapping 13 s against 31 s) or ended
    // better (celar 450009 against 492506) than after giving way
    double ratio = Double.parseDouble(options.freeConfig("fixed-first-rate", "3"));
    double firstRate = (double) fixedFirstNodes / fixedFirstMillis;
    long decisionsBefore = solver.sat().decisions;
    long started = System.nanoTime();
    long lpBefore = lpSolveNanos();
    fixedFirstOutcome = 2;
    return Thread.ofVirtual()
        .start(
            () -> {
              try {
                Thread.sleep(wait);
                // the linear relaxation's solves in the window are not LCG's search, and LCG gets
                // that time again, up to three windows: the first solve tries the extra rows at the
                // root, and on steelmillslab bench_19_6 (MZNC 2019) it took the whole window in 4
                // runs of 10 since #955 (8,000 rows tried), so that LCG had made 150 decisions,
                // had not reached the first search's cost 25 and gave way (27 s instead of 12 s)
                long lp = 0;
                long given = 0;
                while (fixedFirstLcgBest > firstCost && given < 3 * wait) {
                  lp = (lpSolveNanos() - lpBefore) / 1_000_000L;
                  long owed = Math.min(lp - given, 3 * wait - given);
                  if (owed <= 0) {
                    break;
                  }
                  Thread.sleep(owed);
                  given += owed;
                }
                lp = (lpSolveNanos() - lpBefore) / 1_000_000L;
                double lcgMillis =
                    (double) Math.max(1, (System.nanoTime() - started) / 1_000_000L - lp);
                double lcgRate = (solver.sat().decisions - decisionsBefore) / lcgMillis;
                if (options.debug()) {
                  IO.println(
                      "% fixed search first: "
                          + firstRate
                          + " nodes/ms, LCG "
                          + lcgRate
                          + " nodes/ms, LP "
                          + lp
                          + " ms, best "
                          + fixedFirstLcgBest);
                }
                if (fixedFirstLcgBest > firstCost
                    && firstRate >= ratio * lcgRate
                    && !tooLateForFreeSearch(solver)) {
                  fixedFirstOutcome = 3;
                  lcgSlow = true;
                  solver.stop();
                }
              } catch (InterruptedException _) {
                // LCG search ended first
                Thread.currentThread().interrupt();
              }
            });
  }

  // the time the linear relaxation has spent in its solves so far, 0 without one
  private long lpSolveNanos() {
    LinearRelaxation lp = linearRelaxation;
    return lp == null ? 0 : lp.solveNanosSoFar();
  }

  // the best solution of LCG free search before it gave way to free search without learning
  private IntVar[] lcgHinted;
  private int[] lcgHint;

  // the start variables lcgDefaultSelect gave to set times, for the statistics
  private int setTimesStarts;

  // the element positions lcgDefaultSelect branches on first, for the statistics
  private int elementPositionCount;

  // the default search variables lcgDefaultSelect gave to input order instead of dom/wdeg, for the
  // statistics
  private int inputOrderCount;

  /**
   * The branching that the runs of LCG free search alternate with when the model has no search
   * annotation. A model with cumulative or unary resources gets set times on the start variables of
   * its tasks: the task that can start first is started as early as it can. Any other model gets
   * dom/wdeg on the default search variables, smallest value first. The store's constraints fail
   * under LCG too, so their weights grow as without learning. Activity alone misses first solutions
   * this finds, for example on cutstock, where each item's demand is a sum over hundreds of
   * variables. The set variables of the default search come before all of these, branched on as by
   * the free search without learning.
   */
  private SelectChoicePoint<? extends Var> lcgDefaultSelect(Var costVar) {
    SelectChoicePoint<? extends Var> ints = lcgDefaultIntSelect(costVar);
    IntVar[][] rectangles = openRectangles();
    rectangleCount = rectangles.length;
    String placement = options.freeConfig("rect-placement", "first");
    // in a satisfaction model "until the first solution" is every run, as with always, and a
    // static placement leaves dom/wdeg and activity nothing to learn: XCSP 2023 SquarePackingSuite
    // (squares 1..n in a box of their total area) -21 took 15 s instead of 1 s, -23 and -27 found
    // no solution in 240 s instead of 146 s and 20-60 s
    if ("first".equals(placement) && costVar == null) {
      placement = "off";
    }
    if (rectangles.length > 0 && !"off".equals(placement)) {
      // a packing model: the rectangles placed one at a time, bottom-left, before the rest. On the
      // coal stockyard of XCSP 2024 Cargo (stockpiles as rectangles of day by pad position with a
      // variable stay) set times on the stacking starts found no first solution in 600 s on
      // Cargo-16, 19 and 20: the early starts make the stays long and the pads overflow
      boolean always = "always".equals(placement);
      // until the first solution only: placed in every run of this branching, Cargo-07 lost its
      // proof and Cargo-10 ended at 25,850 and 7,750 instead of 5,645 (two seeds at 240 s)
      RectanglePlacementSelect place =
          new RectanglePlacementSelect(rectangles, () -> always || numberSolutions == 0);
      ints = ints == null ? place : new SequenceSelect(List.of(place, ints));
    }
    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
    searchVars.defaultVars();
    List<SetVar> sets = new ArrayList<>();
    for (SetVar s : searchVars.getSetVars()) {
      if (!s.singleton()) {
        sets.add(s);
      }
    }
    if (sets.isEmpty()) {
      return ints;
    }
    // the set variables first, as in the free search without learning: without them the runs of
    // this branching decided the cardinalities of gardner_dinner's intersections and left the sets
    // to activity, and found no solution in 30 s (input order on the sets: 2,242 nodes)
    SelectChoicePoint<SetVar> setSelect = defaultSetSelect(sets.toArray(new SetVar[0]));
    return ints == null ? setSelect : new SequenceSelect(List.of(setSelect, ints));
  }

  // the rectangles lcgDefaultSelect places first, for the statistics
  private int rectangleCount;

  /**
   * Returns the rectangles of the store's non-overlap constraints, each once, that are not yet
   * placed, in the order the store meets them, in the layout of {@link Nooverlap#rectangles()}.
   */
  private IntVar[][] openRectangles() {
    Set<Constraint> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    List<IntVar[]> open = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      for (Constraint c : store.vars[i].dom().constraints()) {
        if (c instanceof Nooverlap diffn && seen.add(c)) {
          for (IntVar[] r : diffn.rectangles()) {
            for (IntVar x : r) {
              if (!x.singleton()) {
                open.add(r);
                break;
              }
            }
          }
        }
      }
    }
    return open.toArray(new IntVar[0][]);
  }

  /** The integer and Boolean part of {@link #lcgDefaultSelect}. */
  private SelectChoicePoint<IntVar> lcgDefaultIntSelect(Var costVar) {
    IntVar[] starts = resourceStarts();
    setTimesStarts = starts.length;
    if (starts.length > 0) {
      // a scheduling model: the task that can start first starts as early as it can (the ties go
      // to the one that must start first), the schedule generation of set times; the activity
      // completes the assignment. dom/wdeg on jobshop la17 reaches a first makespan of 3803 against
      // the optimum 784, and branch and bound then needs 273 solutions to prove it
      SimpleSelect<IntVar> select =
          new SimpleSelect<>(starts, new SmallestMin<>(), new SmallestMax<>(), new IndomainMin<>());
      select.inputOrderTieBreaking = false;
      return select;
    }
    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
    searchVars.defaultVars();
    List<IntVar> vars = new ArrayList<>();
    for (IntVar[] group : List.of(searchVars.getIntVars(), searchVars.getBoolVars())) {
      for (IntVar x : group) {
        if (x != costVar) {
          vars.add(x);
        }
      }
    }
    if (vars.isEmpty()) {
      return null;
    }
    if (DEFINED_LAST) {
      // the defined variables follow from the others, and activity completes them
      IntVar[][] split = definedLast(vars.toArray(new IntVar[0]), true);
      if (split[1].length > 0) {
        SelectChoicePoint<IntVar> undefined =
            defaultIntSelect(new ArrayList<>(Arrays.asList(split[0])));
        if (DEFINED_LAST_ALWAYS) {
          return undefined;
        }
        // until the first solution: afterwards the defined variables, such as the costs of the
        // objective, are branched on as before, smallest value first
        return new SwitchingSelect(undefined, defaultIntSelect(vars), () -> numberSolutions == 0);
      }
    }
    return defaultIntSelect(vars);
  }

  /**
   * The dom/wdeg, or input order, part of {@link #lcgDefaultIntSelect} over the given variables.
   */
  private SelectChoicePoint<IntVar> defaultIntSelect(List<IntVar> vars) {
    IntVar[] positions = elementPositions(vars);
    elementPositionCount = positions.length;
    if (positions.length > 0) {
      // a model of elements over variable lists only, such as x[p[i]] = i (LangfordBin): dom/wdeg
      // on the positions p; the list cells follow from them. On the cells, each in every element's
      // list, dom/wdeg found no Langford sequence of 39 to 120 numbers in 120 s, on the positions
      // all of them in under 6 s
      SimpleSelect<IntVar> select =
          new SimpleSelect<>(positions, new WeightedDegree<>(store), new IndomainMin<>());
      select.inputOrderTieBreaking = false;
      return select;
    }
    if (vars.size() > DOM_WDEG_LIMIT) {
      // dom/wdeg scans every variable at each decision: on the 160,000 cells of XCSP3
      // AztecDiamond-200 that is about 1 ms a decision, and no solution came in 60 s. Input order
      // finds one in 1.2 s without a failure (AztecDiamond 200-300, Takuzu 040/050 and WordDesign1
      // 065 solved at 60 s, none lost on the 17 fast gaps above 20,000 variables)
      inputOrderCount = vars.size();
      return new SimpleSelect<>(vars.toArray(new IntVar[0]), null, new IndomainMin<>());
    }
    SimpleSelect<IntVar> select =
        new SimpleSelect<>(
            vars.toArray(new IntVar[0]), new WeightedDegree<>(store), new IndomainMin<>());
    // ties go to the first variable met, without the input-order lookups per tie
    select.inputOrderTieBreaking = false;
    return select;
  }

  /**
   * The nodes of bin completion that count as one millisecond of the virtual clock (system property
   * {@code jacop.virtualClock.binNodesPerMs}).
   */
  static final long VIRTUAL_BIN_NODES_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.binNodesPerMs", 1000));

  // the items of the bin packing that binCompletionHint packed, 0 when it did not run
  private int binCompletionItems;

  // its nodes and time in milliseconds, and whether it found a packing, for the statistics
  private long binCompletionNodes;

  private long binCompletionTime;

  private boolean binCompletionFound;

  /**
   * Packs the items of a bin packing into as many bins as the lower bound of the objective that
   * bounds the bins used, by bin completion ({@link BinCompletion}), before free search with
   * learning. On the Falkenauer triplets of the OR-Library every bin of an optimal packing is full,
   * and neither LCG nor search without learning found such a packing (t501_10: no solution in 600
   * s, t249_00 88 bins of 83); bin completion finds one in under 2 s whatever the order of the
   * items. The bins are numbered in decreasing order of the items' weights, as the value precedence
   * of the symmetry breaking numbers them, and checked in the store with the objective at the
   * bound; their values become the phase of LCG, whose first run completes the solution, which is
   * optimal. --free-config bin-completion=off turns it off, bin-completion-share (0.05 of the time
   * limit, at most 30 s) bounds its time.
   *
   * @return the bins of the packing and the objective, or null
   */
  // the last bin packing met over the constraints of the cost and of the variables they share
  // with it, searched from the end, so that a variable shared by many of them is read once: the
  // cost of a schedule with 16,000 rows on it read the 16,000 rows of the cost from each of them,
  // for seconds past the time-out
  static Binpacking binPackingNear(IntVar cost) {
    List<Constraint> near = cost.dom().constraints();
    Set<Var> read = Collections.newSetFromMap(new IdentityHashMap<>());
    for (int i = near.size() - 1; i >= 0; i--) {
      Var[] args = near.get(i).arguments().toArray(new Var[0]);
      for (int a = args.length - 1; a >= 0; a--) {
        if (!(args[a] instanceof IntVar x) || !read.add(x)) {
          continue;
        }
        List<Constraint> of = x.dom().constraints();
        for (int k = of.size() - 1; k >= 0; k--) {
          if (of.get(k) instanceof Binpacking b) {
            return b;
          }
        }
      }
    }
    return null;
  }

  private Hint binCompletionHint(Var costVar) {
    if (!(costVar instanceof IntVar cost)
        || !minimize
        || cost.singleton()
        || "off".equals(options.freeConfig("bin-completion", "on"))) {
      return null;
    }
    Binpacking packing = binPackingNear(cost);
    if (packing == null) {
      return null;
    }
    // the root's pending propagation first, as in checkSchedule: a level removed with it still
    // queued drops it, and a linear relaxation not solved yet then took its first solve, whose
    // bounds its cuts take as the root's, at the objective fixed below or at a probe of LCG's root
    if (!rootFixpoint()) {
      return null;
    }
    IntVar[] items = packing.binVariables();
    int[] w = packing.itemWeights();
    IntVar[] loads = packing.loads();
    int k = cost.min();
    int first = packing.minBin();
    if (k <= 0 || k > loads.length || items.length != w.length) {
      return null;
    }
    int capacity = Integer.MAX_VALUE;
    for (int b = 0; b < k; b++) {
      capacity = Math.min(capacity, loads[b].max());
    }
    List<Integer> packed = new ArrayList<>();
    for (int i = 0; i < items.length; i++) {
      if (w[i] < 0) {
        return null;
      }
      if (w[i] > 0) {
        packed.add(i);
      }
    }
    if (packed.isEmpty()) {
      return null;
    }
    // the objective bounds the bins used: with the objective at k, propagation keeps every item in
    // the first k bins, so a packing into k bins is a solution at the objective's bound
    if (!boundsBins(items, cost, k, first)) {
      return null;
    }
    int[] weights = packed.stream().mapToInt(i -> w[i]).toArray();
    long start = System.currentTimeMillis();
    long budget = 30_000;
    if (options.getTimeOut() > 0) {
      // under the virtual clock a share of the whole time-out: the time left on the wall clock
      // depends on how long reading the model took
      budget =
          Math.min(
              budget,
              (long)
                  (Double.parseDouble(options.freeConfig("bin-completion-share", "0.05"))
                      * (CdclSolver.VIRTUAL_CLOCK
                          ? options.getTimeOut()
                          : options.getRemainingTimeOut())));
    }
    long deadline = start + budget;
    BinCompletion search = new BinCompletion(weights, capacity, k, options.getRandomSeed());
    // under the virtual clock the budget counts the nodes of the search, so that it makes the same
    // runs whatever the load of the machine
    long nodeBudget = budget * VIRTUAL_BIN_NODES_PER_MS;
    int[][] bins =
        search.run(
            CdclSolver.VIRTUAL_CLOCK
                ? () -> search.nodes() > nodeBudget
                : () -> System.currentTimeMillis() > deadline);
    binCompletionItems = weights.length;
    binCompletionNodes = search.nodes();
    binCompletionTime = System.currentTimeMillis() - start;
    if (bins == null) {
      return null;
    }
    // the items in decreasing order of weight, ties in model order, as the precedence chain
    List<Integer> order = new ArrayList<>(packed);
    order.sort((x, y) -> Integer.compare(w[y], w[x]));
    IntVar[] hinted = hintedVariables();
    int[] values = numberBins(items, w, bins, order, cost, k, first, hinted);
    if (values == null) {
      return null;
    }
    binCompletionFound = true;
    scheduledCost = k;
    return new Hint(hinted, values);
  }

  /** Whether propagation with the objective at k leaves every item in bins first..first+k-1. */
  private boolean boundsBins(IntVar[] items, IntVar cost, int k, int first) {
    int base = store.level;
    assert propagated() : "boundsBins opens a level with propagation queued";
    store.setLevel(base + 1);
    try {
      cost.domain.in(store.level, cost, k, k);
      if (!diveConsistency()) {
        return false;
      }
      for (IntVar x : items) {
        if (x.min() < first || x.max() >= first + k) {
          return false;
        }
      }
      return true;
    } catch (FailException e) {
      return false;
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
  }

  /**
   * Numbers the bins of a packing in the store with the objective at k. The items of one weight are
   * interchangeable, so an item takes a bin of the packing that still holds its weight: in the
   * given order an item fixed already keeps its value, the others take, among those bins, the
   * numbered one with the smallest value left in their domain, or else a new bin, numbered by the
   * smallest value of the domain not taken by another bin; propagation after each item keeps the
   * lex-leader and precedence constraints of the symmetry breaking.
   *
   * <p>The other variables then take values by {@link #completeSolution}, which prints the
   * solution.
   *
   * @return the values of hinted in the solution, or null when the store rejects the packing or no
   *     solution completes it
   */
  private int[] numberBins(
      IntVar[] items,
      int[] w,
      int[][] bins,
      List<Integer> order,
      IntVar cost,
      int k,
      int first,
      IntVar[] hinted) {
    // the weights each bin of the packing still holds
    List<Map<Integer, Integer>> left = new ArrayList<>();
    for (int[] bin : bins) {
      Map<Integer, Integer> m = new HashMap<>();
      for (int x : bin) {
        m.merge(x, 1, Integer::sum);
      }
      left.add(m);
    }
    int[] number = new int[bins.length];
    Arrays.fill(number, Integer.MIN_VALUE);
    Set<Integer> taken = new HashSet<>();
    List<Integer> fixedFirst = new ArrayList<>();
    for (int i : order) {
      if (items[i].singleton()) {
        fixedFirst.add(i);
      }
    }
    for (int i : order) {
      if (!items[i].singleton()) {
        fixedFirst.add(i);
      }
    }
    int base = store.level;
    assert propagated() : "numberBins opens a level with propagation queued";
    store.setLevel(base + 1);
    try {
      cost.domain.in(store.level, cost, k, k);
      if (!diveConsistency()) {
        return null;
      }
      for (int i : fixedFirst) {
        int chosen = -1;
        int value = Integer.MAX_VALUE;
        for (int b = 0; b < bins.length; b++) {
          if (left.get(b).getOrDefault(w[i], 0) == 0) {
            continue;
          }
          int v = number[b];
          if (v == Integer.MIN_VALUE) {
            // a new bin: the smallest value of the item's domain that no bin took
            v = Integer.MAX_VALUE;
            for (int x = first; x < first + k; x++) {
              if (!taken.contains(x) && items[i].domain.contains(x)) {
                v = x;
                break;
              }
            }
          } else if (!items[i].domain.contains(v)) {
            continue;
          }
          if (items[i].singleton() && v != items[i].value()) {
            continue;
          }
          if (v < value) {
            value = v;
            chosen = b;
          }
        }
        if (chosen < 0 || value == Integer.MAX_VALUE) {
          return null;
        }
        if (number[chosen] == Integer.MIN_VALUE) {
          number[chosen] = value;
          taken.add(value);
        }
        left.get(chosen).merge(w[i], -1, Integer::sum);
        items[i].domain.in(store.level, items[i], value, value);
        if (!diveConsistency()) {
          return null;
        }
      }
      return completeSolution(hinted);
    } catch (FailException e) {
      return null;
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
  }

  /**
   * Completes the solution of the store at the current level: each variable not fixed takes its
   * smallest value, or 1 first for a Boolean that a collected clause holds positively, with
   * propagation after each, the other value when that fails. The clauses the SAT translation
   * collected are not in the store, so the solution is checked against them before it is printed.
   *
   * @param hinted the variables of the solution, those not fixed at the root
   * @return their values, or null when no value of a variable is left or a collected clause is
   *     false
   */
  private int[] completeSolution(IntVar[] hinted) {
    List<IntVar[][]> clauses = sat.collectedClauses();
    Set<IntVar> positive = Collections.newSetFromMap(new IdentityHashMap<>());
    for (IntVar[][] clause : clauses) {
      positive.addAll(Arrays.asList(clause[0]));
    }
    for (IntVar x : hinted) {
      if (x.singleton()) {
        continue;
      }
      int preferred = positive.contains(x) && x.max() == 1 ? 1 : x.min();
      int other = preferred == x.min() ? x.max() : x.min();
      if (!tryValue(x, preferred) && (other == preferred || !tryValue(x, other))) {
        return null;
      }
    }
    for (IntVar[][] clause : clauses) {
      boolean holds = false;
      for (IntVar x : clause[0]) {
        holds |= x.singleton(1);
      }
      for (IntVar x : clause[1]) {
        holds |= x.singleton(0);
      }
      if (!holds) {
        return null;
      }
    }
    int[] values = new int[hinted.length];
    for (int k = 0; k < hinted.length; k++) {
      if (!hinted[k].singleton()) {
        return null;
      }
      values[k] = hinted[k].value();
    }
    printSolution();
    return values;
  }

  /** Fixes x to v at a new level and propagates; on failure removes the level again. */
  private boolean tryValue(IntVar x, int v) {
    int level = store.level;
    assert propagated() : "tryValue opens a level with propagation queued";
    store.setLevel(level + 1);
    try {
      x.domain.in(store.level, x, v, v);
      if (diveConsistency()) {
        return true;
      }
    } catch (FailException e) {
      // the value fails; the level is removed below
    }
    store.removeLevel(store.level);
    store.setLevel(level);
    return false;
  }

  // the slots of a cardinality with fixed counts that slotDive fills, for the statistics
  private int countSlotCount;

  // the time of slotDive in milliseconds, for the statistics
  private long countSlotDiveTime;

  /**
   * Dives through the slots of a cardinality with fixed counts before free search with learning, as
   * first fit decreasing does: input order, largest value first, without learning, until the first
   * solution or a share of the time. On the slot model of XCSP 2024 BinPacking, where x[i][j] is
   * the weight of the j-th item in bin i and every weight occurs a fixed number of times, LCG free
   * search made about 30 conflicts a second (each explanation of the cardinality about 85 literals)
   * and found no solution in 600 s on n3c2w1a and n3c3w4a; this dive finds 91, the optimum of
   * n3c2w1a, at once. Under LCG the reifications and the objective live in SAT clauses, which the
   * store does not see, so the dive keeps the values of the slots only: they become the phase of
   * LCG and the start of the default branching's runs, and the first run completes the solution.
   *
   * @return the hint of the dive's solution, or null when there is no such cardinality or none was
   *     found
   */
  private Hint slotDive(Var costVar) {
    if (!(costVar instanceof IntVar) || "off".equals(options.freeConfig("slot-dive", "on"))) {
      return null;
    }
    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
    searchVars.defaultVars();
    // the defined variables, such as the truth of x[i][0] != 0 of a bin in use, follow the slots
    Set<Var> defined = Collections.newSetFromMap(new IdentityHashMap<>());
    defined.addAll(dictionary.definedVariables);
    List<IntVar> vars = new ArrayList<>();
    for (IntVar[] group : List.of(searchVars.getIntVars(), searchVars.getBoolVars())) {
      for (IntVar x : group) {
        if (x != costVar && !defined.contains(x)) {
          vars.add(x);
        }
      }
    }
    IntVar[] slots = fixedCountSlots(vars);
    countSlotCount = slots.length;
    if (slots.length == 0 || !rootFixpoint()) {
      return null;
    }
    // under the virtual clock a share of the whole time-out: the time left on the wall clock
    // depends on how long reading the model took
    long budget =
        options.getTimeOut() > 0
            ? (long)
                (Double.parseDouble(options.freeConfig("slot-dive-share", "0.05"))
                    * (CdclSolver.VIRTUAL_CLOCK
                        ? options.getTimeOut()
                        : options.getRemainingTimeOut()))
            : 10_000;
    long start = System.currentTimeMillis();
    int[][] found = new int[1][];
    DepthFirstSearch<IntVar> dive = new DepthFirstSearch<>();
    dive.setPrintInfo(false);
    dive.setAssignSolution(false);
    if (CdclSolver.VIRTUAL_CLOCK) {
      // the budget counts the calls of consistency at the rate of free search, so that the dive
      // stops at the same node whatever the load of the machine
      long endCalls =
          store.numberConsistencyCalls
              + Math.max(1, budget) * FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
      dive.setConsistencyListener(
          new ConsistencyListener() {
            @Override
            public boolean executeAfterConsistency(boolean consistent) {
              if (store.numberConsistencyCalls >= endCalls) {
                // a time-out of -1 stops the search at the next node
                dive.setTimeOutMilliseconds(-1);
              }
              return consistent;
            }

            @Override
            public void setChildrenListeners(ConsistencyListener[] children) {
              // no children
            }

            @Override
            public void setChildrenListeners(ConsistencyListener child) {
              // no children
            }
          });
    } else {
      dive.setTimeOutMilliseconds(Math.max(1, budget));
    }
    dive.setSolutionListener(
        new SimpleSolutionListener<>() {
          @Override
          public boolean executeAfterSolution(
              Search<IntVar> search, SelectChoicePoint<IntVar> select) {
            int[] values = new int[slots.length];
            for (int i = 0; i < slots.length; i++) {
              values[i] = slots[i].value();
            }
            found[0] = values;
            return true;
          }
        });
    dive.labeling(store, new SimpleSelect<>(slots, null, new IndomainMax<>()));
    countSlotDiveTime = System.currentTimeMillis() - start;
    if (options.debug()) {
      IO.println(
          "% slot dive: "
              + slots.length
              + " slots, "
              + (found[0] == null ? "no solution" : "a solution")
              + " in "
              + countSlotDiveTime
              + " ms");
    }
    return found[0] == null ? null : new Hint(slots, found[0]);
  }

  /**
   * Returns the list of a cardinality constraint with fixed counts, in the order of the model, when
   * it holds every one of the given variables that is not fixed; otherwise none.
   */
  private IntVar[] fixedCountSlots(List<IntVar> vars) {
    Set<Constraint> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    for (int i = 0; i < store.size(); i++) {
      for (Constraint c : store.vars[i].dom().constraints()) {
        if (c instanceof CountValuesBounds count && seen.add(c) && count.fixedCounts()) {
          IntVar[] list = count.list();
          Set<IntVar> in = Collections.newSetFromMap(new IdentityHashMap<>());
          in.addAll(Arrays.asList(list));
          boolean covers = true;
          for (IntVar x : vars) {
            // a variable in no constraint, such as a cell outside the board of an XCSP grid,
            // takes any value of its domain and leaves the dive's solution one
            if (!x.singleton() && !in.contains(x) && x.dom().sizeConstraints() > 0) {
              covers = false;
              break;
            }
          }
          if (covers) {
            return list;
          }
        }
      }
    }
    return new IntVar[0];
  }

  /**
   * Returns the index variables, not yet fixed, of the element constraints over variable lists, in
   * the order the store meets them, when every one of the given variables that is not fixed is in
   * the scope of such an element; otherwise none.
   */
  private IntVar[] elementPositions(List<IntVar> vars) {
    Set<Constraint> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    Set<Var> covered = Collections.newSetFromMap(new IdentityHashMap<>());
    Set<IntVar> indices = Collections.newSetFromMap(new IdentityHashMap<>());
    List<IntVar> ordered = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      for (Constraint c : store.vars[i].dom().constraints()) {
        if ((c instanceof ElementVariable || c instanceof ElementVariableFast) && seen.add(c)) {
          covered.addAll(c.arguments());
          IntVar index = ((AbstractElement) c).index();
          if (!index.singleton() && indices.add(index)) {
            ordered.add(index);
          }
        }
      }
    }
    if (ordered.isEmpty()) {
      return new IntVar[0];
    }
    for (IntVar x : vars) {
      if (!x.singleton() && !covered.contains(x)) {
        return new IntVar[0];
      }
    }
    return ordered.toArray(new IntVar[0]);
  }

  /**
   * Returns the start variables, not yet fixed, of the cumulative and unary resource constraints of
   * the store, each once, in the order the store meets them.
   */
  private IntVar[] resourceStarts() {
    Set<Constraint> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    Set<IntVar> starts = Collections.newSetFromMap(new IdentityHashMap<>());
    List<IntVar> ordered = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      for (Constraint c : store.vars[i].dom().constraints()) {
        if (c instanceof CumulativeBasic resource && seen.add(c)) {
          for (IntVar x : resource.tasks()[0]) {
            if (!x.singleton() && starts.add(x)) {
              ordered.add(x);
            }
          }
        }
      }
    }
    return ordered.toArray(new IntVar[0]);
  }

  // the slices of search without learning while LCG optimisation had no solution
  private void printUnsolvedSliceStatistics() {
    if (lcgUnsolvedSlices > 0) {
      IO.println("%%%mzn-stat: lcgUnsolvedSlices=" + lcgUnsolvedSlices);
      IO.println("%%%mzn-stat: lcgSlowUnsolved=" + lcgSlowUnsolved);
    }
  }

  private void printLcgStatistics(boolean interrupted) {
    boolean complete = lcgStatus != CdclSolver.UNKNOWN;
    // -n N stopped the search at its N-th solution: no time-out
    boolean limitReached =
        options.getNumberSolutions() > 0 && numberSolutions >= options.getNumberSolutions();
    printResultStatus(
        interrupted, numberSolutions > 0, !complete && !limitReached, complete && !interrupted);
    if (options.getStatistics()) {
      printStatisticsOutput(numberSolutions);
      if (numberSolutions > 0 && costVariable instanceof IntVar) {
        // the cost variable is the negated objective under maximisation
        int value = lcgLastCost;
        IO.println(MZN_STAT_OBJECTIVE + objectiveValue(minimize ? value : -value));
      }
      if (pureSat != null && clausalSolved) {
        IO.println("%%%mzn-stat: clausalModel=true");
      } else if (pureSat != null) {
        IO.println("%%%mzn-stat: pureClauseModel=true");
        IO.println("%%%mzn-stat: pureClauseShaped=" + pureShaped);
        IO.println("%%%mzn-stat: pureClauseLexPairs=" + pureLexPairs);
        IO.println("%%%mzn-stat: pureClauseCardinalities=" + pureCardinalities);
        if (pureComplementFixed) {
          IO.println("%%%mzn-stat: complementSymmetry=true");
        }
      } else if (options.searchStatistics()) {
        printLcgExplanationStatistics();
        if (lcg != null && lcg.blockedSolutions > 0) {
          // the solutions of -a or -n that LCG excluded, by the negation of their decisions or by
          // one literal per printed variable
          IO.println("%%%mzn-stat: lcgBlockedSolutions=" + lcg.blockedSolutions);
          IO.println("%%%mzn-stat: lcgDecisionBlocked=" + lcg.decisionBlocked);
        }
        if (lcgCopSlices > 0) {
          IO.println("%%%mzn-stat: lcgCopSlices=" + lcgCopSlices);
        }
        if (lcgSatSlices > 0) {
          // slices of search without learning between runs of LCG on a satisfaction model
          IO.println("%%%mzn-stat: lcgSatSlices=" + lcgSatSlices);
        }
        if (fixedTasteOutcome > 0) {
          // the taste of fixed satisfaction search: lcg (LCG went on) or cp (without learning)
          IO.println("%%%mzn-stat: lcgFixedTaste=" + (fixedTasteOutcome == 2 ? "cp" : "lcg"));
        }
        printUnsolvedSliceStatistics();
        if (lcgSlowDeferred > 0) {
          // LCG made too few conflicts but kept finding better solutions or bounds
          IO.println("%%%mzn-stat: lcgSlowDeferred=" + lcgSlowDeferred);
        }
        if (lcgSlowCoreKeeps > 0) {
          // LCG made too few conflicts but its core-guided phase kept finding cores
          IO.println("%%%mzn-stat: lcgSlowCoreKeeps=" + lcgSlowCoreKeeps);
        }
        if (lcgSlowDeep) {
          // LCG made too few conflicts but went deep between them, so it was kept
          IO.println("%%%mzn-stat: lcgSlowDeep=true");
        }
      }
    }
  }

  /**
   * Prints the LCG counts: atoms given to the SAT solver, reasons it asked for, and per constraint
   * class the reasons and failures explained, the share given by the generic reason and the average
   * number of atoms.
   */
  private void printLcgExplanationStatistics() {
    long reasons = 0;
    long generic = 0;
    long atoms = 0;
    StringBuilder perClass = new StringBuilder();
    for (Map.Entry<String, long[]> e : lcg.explanationStatistics().entrySet()) {
      long[] n = e.getValue();
      reasons += n[0] + n[3];
      generic += n[1] + n[4];
      atoms += n[2] + n[5];
      perClass
          .append("%% lcg ")
          .append(e.getKey())
          .append(": reasons=")
          .append(n[0])
          .append(" generic=")
          .append(n[1])
          .append(" avgAtoms=")
          .append(nf.format(n[0] == 0 ? 0 : (double) n[2] / n[0]))
          .append(" failures=")
          .append(n[3])
          .append(" generic=")
          .append(n[4])
          .append(" avgAtoms=")
          .append(nf.format(n[3] == 0 ? 0 : (double) n[5] / n[3]));
      if (n[6] + n[7] > 0) {
        perClass.append(" replayed=").append(n[6]).append('/').append(n[7]);
      }
      perClass.append('\n');
    }
    if (!lcg.linearStatistics().isEmpty()) {
      perClass.append("%% lcg-linear");
      for (Map.Entry<String, Long> e : lcg.linearStatistics().entrySet()) {
        perClass.append(' ').append(e.getKey()).append('=').append(e.getValue());
      }
      perClass.append('\n');
    }
    for (Map.Entry<String, long[]> e : lcg.minimalityStatistics().entrySet()) {
      long[] n = e.getValue();
      perClass
          .append("%% lcg-min ")
          .append(e.getKey())
          .append(": sampled=")
          .append(n[0])
          .append(" atoms=")
          .append(n[1])
          .append(" needed=")
          .append(n[2])
          .append(" lifted=")
          .append(n[3])
          .append(" beyond=")
          .append(n[4])
          .append(" unchecked=")
          .append(n[5])
          .append(" liftable=")
          .append(n[6])
          .append('\n');
    }
    IO.print(
        "%%%mzn-stat: lcgAtoms="
            + lcg.atomsPropagated
            + "\n%%%mzn-stat: lcgAtomLiterals="
            + lcg.atomLiterals
            + "\n%%%mzn-stat: lcgAtomLiteralsLearnt="
            + lcg.atomLiteralsLearnt
            + "\n%%%mzn-stat: lcgLiteralsReleased="
            + lcg.literalsReleased
            + "\n%%%mzn-stat: lcgDeferredAtoms="
            + lcg.deferredAtoms
            + "\n%%%mzn-stat: lcgLiftedLiterals="
            + lcg.liftedLiterals
            + "\n%%%mzn-stat: lcgValueLiterals="
            + lcg.valueLiterals
            + "\n%%%mzn-stat: lcgBoundLiterals="
            + lcg.boundLiterals
            + "\n%%%mzn-stat: lcgEqualityLiterals="
            + lcg.equalityLiterals
            + "\n%%%mzn-stat: lcgTransientLiterals="
            + lcg.transientLiterals
            + "\n%%%mzn-stat: lcgAuxiliaryVariables="
            + lcg.auxiliaryVariables
            + "\n%%%mzn-stat: lcgGraphClauseConstraints="
            + lcg.graphConstraintsEncoded
            + "\n%%%mzn-stat: lcgGraphConstraintsTooLarge="
            + lcg.graphConstraintsTooLarge
            + "\n%%%mzn-stat: lcgConstraintsAsClauses="
            + lcg.constraintsAsClauses
            + "\n%%%mzn-stat: lcgClauseShaped="
            + lcg.clauseShapedConstraints
            + "\n%%%mzn-stat: lcgConstraintClauses="
            + lcg.constraintClauses
            + "\n%%%mzn-stat: lcgDefaultCounters="
            + lcg.defaultCounters
            + "\n%%%mzn-stat: lcgLazyCounters="
            + lcg.lazyCountersEncoded
            + "\n%%%mzn-stat: lcgGccsAsClauses="
            + lcg.gccsAsClauses
            + "\n%%%mzn-stat: lcgPermutationsAsClauses="
            + lcg.permutationsAsClauses
            + "\n%%%mzn-stat: lcgTablesAsClauses="
            + lcg.tablesAsClauses
            + "\n%%%mzn-stat: lcgCompressedTablesAsClauses="
            + lcg.compressedTablesAsClauses
            + "\n%%%mzn-stat: lcgBooleanTablesAsClauses="
            + lcg.booleanTablesAsClauses
            + "\n%%%mzn-stat: lcgTableClauses="
            + lcg.tableClauses
            + "\n%%%mzn-stat: lcgTableTupleLiterals="
            + lcg.tableTupleLiterals
            + "\n%%%mzn-stat: lcgPureClauses="
            + lcg.pureClauses
            + "\n%%%mzn-stat: lcgImpliedClauses="
            + lcg.impliedClauses
            + "\n%%%mzn-stat: lcgSatVariables="
            + lcg.sat().numVars()
            + "\n%%%mzn-stat: lcgSatConflicts="
            + lcg.sat().conflicts
            + "\n%%%mzn-stat: lcgUnkeptReasons="
            + lcg.sat().unkeptReasons
            + "\n%%%mzn-stat: lcgExpandedLiterals="
            + lcg.sat().expandedLiterals
            + "\n%%%mzn-stat: lcgChronoBacktracks="
            + lcg.sat().lazyChronoBacktracks
            + "\n%%%mzn-stat: lcgConflictLevels="
            + lcg.sat().conflictLevels
            + "\n%%%mzn-stat: lcgBackjumpLevels="
            + lcg.sat().backjumpLevels
            + "\n%%%mzn-stat: lcgLbdSum="
            + lcg.sat().lbdSum()
            + "\n%%%mzn-stat: lcgLearntLiterals="
            + lcg.sat().learntLiterals
            + "\n%%%mzn-stat: lcgSatDecisions="
            + lcg.sat().decisions
            + "\n%%%mzn-stat: lcgCompletedModels="
            + lcg.completedModels
            + "\n%%%mzn-stat: lcgCompletionDecisions="
            + lcg.completionDecisions
            + "\n%%%mzn-stat: lcgSatPropagations="
            + lcg.sat().propagations
            + "\n%%%mzn-stat: lcgExplanations="
            + reasons
            + "\n%%%mzn-stat: lcgGenericShare="
            + nf.format(reasons == 0 ? 0 : (double) generic / reasons)
            + "\n%%%mzn-stat: lcgAvgExplanation="
            + nf.format(reasons == 0 ? 0 : (double) atoms / reasons)
            + "\n%%%mzn-stat: lcgRestarts="
            + lcg.sat().restarts
            + "\n%%%mzn-stat: lcgRepresolves="
            + lcg.represolves
            + "\n%%%mzn-stat: lcgRepresolveEntailed="
            + lcg.represolveEntailed
            + "\n%%%mzn-stat: lcgAnnotationDecisions="
            + lcg.annotationDecisions
            + "\n%%%mzn-stat: lcgAnnotationDropped="
            + (lcg.annotationDropped() ? 1 : 0)
            + "\n%%%mzn-stat: lcgGuideDecisions="
            + lcg.guideDecisions
            + "\n%%%mzn-stat: lcgSearchDecisions="
            + lcg.searchDecisions
            + "\n%%%mzn-stat: lcgBooleanVariables="
            + lcg.booleanVariables
            + "\n%%%mzn-stat: lcgWideVariables="
            + lcg.wideVariables
            + "\n%%%mzn-stat: lcgBooleansFirst="
            + lcg.booleansFirst()
            + "\n%%%mzn-stat: lcgBooleansFirstTurns="
            + lcg.booleansFirstTurnsBeforeSolution
            + "\n%%%mzn-stat: lcgFullFixpoint="
            + lcg.fullFixpoint()
            + "\n%%%mzn-stat: lcgLateVariables="
            + lcg.lateVariables
            + "\n%%%mzn-stat: lcgSetTimesStarts="
            + setTimesStarts
            + "\n%%%mzn-stat: lcgRectangles="
            + rectangleCount
            + "\n%%%mzn-stat: slotDiveSlots="
            + countSlotCount
            + "\n%%%mzn-stat: slotDiveTime="
            + countSlotDiveTime / 1e3
            + (binCompletionItems > 0
                ? "\n%%%mzn-stat: binCompletionItems="
                    + binCompletionItems
                    + "\n%%%mzn-stat: binCompletionNodes="
                    + binCompletionNodes
                    + "\n%%%mzn-stat: binCompletionTime="
                    + binCompletionTime / 1e3
                    + "\n%%%mzn-stat: binCompletionFound="
                    + binCompletionFound
                : "")
            + "\n%%%mzn-stat: lcgElementPositions="
            + elementPositionCount
            + "\n%%%mzn-stat: lcgInputOrder="
            + inputOrderCount
            + "\n%%%mzn-stat: lcgSplitSums="
            + dictionary.splitSums().size()
            + "\n%%%mzn-stat: lcgSplitCounts="
            + dictionary.splitCounts().size()
            + "\n%%%mzn-stat: lcgLateDecisions="
            + lcg.lateDecisions
            + "\n%%%mzn-stat: lcgTargetDecisions="
            + lcg.targetDecisions
            + "\n%%%mzn-stat: lcgTargetSnapshots="
            + lcg.targetSnapshots
            + "\n%%%mzn-stat: lcgLearntAvg="
            + nf.format((double) lcg.sat().learntLiterals / Math.max(1, lcg.sat().conflicts))
            + "\n%%%mzn-stat: lcgSemanticallyRemoved="
            + lcg.sat().semanticallyRemoved
            + "\n%%%mzn-stat: lcgSemanticUips="
            + lcg.sat().semanticUips
            + "\n%%%mzn-stat: lcgDominatedAtoms="
            + lcg.dominatedAtoms
            + "\n%%%mzn-stat: lcgLowerBoundRuns="
            + lcg.lowerBoundRuns
            + "\n%%%mzn-stat: lcgLowerBoundRaised="
            + lcg.lowerBoundRaised
            + bisectStatistics(lcg)
            + coreStatistics()
            + lnsStatistics(lcg.lns())
            + (lcg.lnsStallSkips > 0 ? "\n%%%mzn-stat: lcgLnsStallSkips=" + lcg.lnsStallSkips : "")
            + sharingStatistics(lcg)
            + "\n%%%mzn-stat-end\n"
            + perClass);
  }

  /**
   * Shares short learnt clauses and root bounds with the portfolio's other LCG threads, which solve
   * the same model; not with presolve on, whose rules may run differently in each thread. After
   * symmetry breaking, which the model does not imply, the thread reads the clauses of threads that
   * posted no symmetry breaking or the same, and its own go to the latter only. {@code
   * --free-config share-clauses=<size>} sets the largest clause shared (default 8, 0 turns sharing
   * off), {@code share-lbd=<lbd>} its largest LBD (default 2).
   */
  private void shareClauses(Portfolio.Worker worker) {
    int size = Integer.parseInt(options.freeConfig("share-clauses", "8"));
    if (options.presolve() != Options.Presolve.OFF || size <= 0) {
      return;
    }
    int lbd = Integer.parseInt(options.freeConfig("share-lbd", "2"));
    Map<IntVar, String> names = new IdentityHashMap<>();
    for (String name : dictionary.variableTable.keySet()) {
      IntVar x = dictionary.getVariable(name);
      if (x != null) {
        names.putIfAbsent(x, name);
      }
    }
    String added = sharedModel(names);
    if (added == null) {
      return;
    }
    lcg.setSharedClauses(worker.sharedClauses(), added, names::get, size, lbd);
    // the tree's cubes are also over the elements of arrays of variables, on which the model
    // usually branches: with its scalar variables alone, a knapsack declared as an array split
    // only on the objective, and its last cube stayed with one thread while three waited
    if ("1".equals(options.freeConfig("lcg-tree-split", "0"))
        && !lcg.setSharedTree(worker.sharedTree(), added, modelVariableNames()::get)) {
      FzConsole.printlnErr("%% portfolio: this thread cannot join the split search");
    }
  }

  /**
   * What this thread adds to the model of the portfolio, as {@link SymmetryBreaking#added} names
   * it, followed by the covering dominance fixings, or null when a constraint has a variable with
   * no name.
   */
  private String sharedModel(Map<IntVar, String> names) {
    String added = symmetry == null ? "" : symmetry.added(names::get);
    if (added != null && coveringFixed > 0) {
      added += "covering" + coveringFixed + ";";
    }
    return added;
  }

  // the probes of dichotomic bound search (lcg-bisect), when it ran
  private static String bisectStatistics(LcgSolver lcg) {
    if (lcg.bisectProbes == 0 && !lcg.uncoredBisection()) {
      return "";
    }
    return "\n%%%mzn-stat: lcgBisectUncored="
        + lcg.uncoredBisection()
        + "\n%%%mzn-stat: lcgBisectProbes="
        + lcg.bisectProbes
        + "\n%%%mzn-stat: lcgBisectRaised="
        + lcg.bisectRaised
        + "\n%%%mzn-stat: lcgBisectLimits="
        + lcg.bisectLimits;
  }

  private static String sharingStatistics(LcgSolver lcg) {
    if (lcg.clausesExported + lcg.boundsExported + lcg.clausesImported + lcg.clausesSkipped == 0) {
      return "";
    }
    return "\n%%%mzn-stat: lcgClausesExported="
        + lcg.clausesExported
        + "\n%%%mzn-stat: lcgBoundsExported="
        + lcg.boundsExported
        + "\n%%%mzn-stat: lcgClausesImported="
        + lcg.clausesImported
        + "\n%%%mzn-stat: lcgClausesSkipped="
        + lcg.clausesSkipped
        + "\n%%%mzn-stat: lcgSharedPhases="
        + lcg.sharedPhases;
  }

  private String jumpStatistics() {
    if (lcg.jumpRuns + lcg.jumpsRaised + lcg.jumpLimits == 0) {
      return "";
    }
    return "\n%%%mzn-stat: lcgJumpRuns="
        + lcg.jumpRuns
        + "\n%%%mzn-stat: lcgJumpSolutions="
        + lcg.jumpSolutions
        + "\n%%%mzn-stat: lcgJumpsRaised="
        + lcg.jumpsRaised
        + "\n%%%mzn-stat: lcgJumpLimits="
        + lcg.jumpLimits;
  }

  private String coreStatistics() {
    CoreSearch core = lcg.coreSearch();
    if (core == null) {
      return jumpStatistics();
    }
    return "\n%%%mzn-stat: lcgCores="
        + core.cores
        + "\n%%%mzn-stat: lcgCoreLiterals="
        + core.coreLiterals
        + "\n%%%mzn-stat: lcgCoreHardened="
        + core.hardened
        + "\n%%%mzn-stat: lcgCoreAmoGroups="
        + core.amoGroups
        + "\n%%%mzn-stat: lcgCoreAmoBound="
        + core.amoBound
        + "\n%%%mzn-stat: lcgCoreRegroups="
        + core.regroups
        + "\n%%%mzn-stat: lcgCoreNoSolutionStops="
        + core.noSolutionStops
        + "\n%%%mzn-stat: lcgCoreShrunk="
        + core.coreShrunk
        + "\n%%%mzn-stat: lcgCoreExhausted="
        + core.exhaustedOutputs
        + "\n%%%mzn-stat: lcgCoreExhaustDiscounted="
        + core.exhaustDiscounted
        + "\n%%%mzn-stat: lcgCoreExhaustSolutions="
        + core.exhaustSolutions
        + "\n%%%mzn-stat: lcgCoreStallStops="
        + core.stallStops
        + "\n%%%mzn-stat: lcgCoreLimitStops="
        + core.limitStops
        + "\n%%%mzn-stat: lcgCoreClockStops="
        + lcg.clockStops
        + "\n%%%mzn-stat: lcgCoreSkips="
        + lcg.coreSkips
        + "\n%%%mzn-stat: lcgCoreProbeSkips="
        + lcg.probeSkips
        + "\n%%%mzn-stat: lcgCoreProbeHalfWays="
        + lcg.probeHalfWays
        + "\n%%%mzn-stat: lcgCoreProbeRateKeeps="
        + lcg.probeRateKeeps
        + "\n%%%mzn-stat: lcgCoreTermsBySpanRatio="
        + core.termsBySpanRatio
        + "\n%%%mzn-stat: lcgCoreNarrowTerms="
        + core.narrowTerms
        + "\n%%%mzn-stat: lcgBoundDives="
        + lcg.boundDives
        + "\n%%%mzn-stat: lcgBoundDiveSolutions="
        + lcg.boundDiveSolutions
        + jumpStatistics()
        + "\n%%%mzn-stat: lcgWork="
        + lcg.sat().work()
        + "\n%%%mzn-stat: lcgSatPropagations="
        + lcg.sat().propagations
        + "\n%%%mzn-stat: lcgConsistencyCalls="
        + store.numberConsistencyCalls
        + "\n%%%mzn-stat: lcgHeldFailures="
        + lcg.heldFailures
        + "\n%%%mzn-stat: lcgCoreBound="
        + (minimize ? core.lowerBound : -core.lowerBound)
        + "\n%%%mzn-stat: lcgCoreObjectiveProbes="
        + core.objectiveProbes
        + "\n%%%mzn-stat: lcgCoreProbeStops="
        + core.probeStops;
  }

  // the fewest variables not defined by a constraint that the neighbourhoods keep to; with fewer,
  // nearly every variable is defined by a chain of constraints from a handful of roots (one bit of
  // pattern-set-mining, two of ionosphere and atp-stage2), and fixing them all or none is no
  // neighbourhood: the neighbourhoods take every variable, as when none is independent. Models with
  // a few more roots are real neighbourhoods over them: city-position city-5-06 (8 roots) proves
  // its
  // optimum twice as fast under -f with its 8 roots as with every variable
  static final int MIN_LNS_INDEPENDENT = 3;

  /**
   * It tells whether the neighbourhoods of large neighbourhood search keep to the variables that no
   * constraint defines.
   *
   * @param independent the number of decision variables that no constraint defines
   * @return true when there are enough of them to make neighbourhoods
   */
  static boolean lnsKeepsIndependent(int independent) {
    return independent >= MIN_LNS_INDEPENDENT;
  }

  /**
   * The neighbourhoods of large neighbourhood search over the decision variables of the model, or
   * null when there is no integer objective or --free-config lns=0 turns it off.
   */
  private AdaptiveLns lnsNeighbourhoods(Var costVar) {
    if (!(costVar instanceof IntVar cost) || !"1".equals(options.freeConfig("lns", "1"))) {
      return null;
    }
    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
    searchVars.defaultVars();
    LinkedHashSet<IntVar> vars = new LinkedHashSet<>(Arrays.asList(searchVars.getIntVars()));
    vars.addAll(Arrays.asList(searchVars.getBoolVars()));
    vars.remove(cost);
    if (objectiveVariable instanceof IntVar o) {
      vars.remove(o);
    }
    if ("1".equals(options.freeConfig("lns-defined", "1"))) {
      // a variable defined by a constraint follows from the others: fixed with them it adds
      // nothing, fixed without them it keeps the relaxed ones from moving
      Set<Var> defined = Collections.newSetFromMap(new IdentityHashMap<>());
      defined.addAll(dictionary.definedVariables);
      List<IntVar> independent = new ArrayList<>();
      for (IntVar x : vars) {
        if (!defined.contains(x)) {
          independent.add(x);
        }
      }
      if (lnsKeepsIndependent(independent.size())) {
        vars = new LinkedHashSet<>(independent);
      }
    }
    if (vars.isEmpty()) {
      return null;
    }
    AdaptiveLns lns =
        new AdaptiveLns(
            store, vars.toArray(new IntVar[0]), cost, new Random(Store.getRandom().nextLong()));
    if (!"0".equals(options.freeConfig("lns-routes", "1"))) {
      for (Routes r : dictionary.lnsRoutes()) {
        lns.addRoutes(r);
      }
      if (!"0".equals(options.freeConfig("lns-successors", "1"))) {
        for (IntVar[] x : dictionary.lnsSuccessors()) {
          lns.addSuccessors(x, 1);
        }
      }
    } else {
      lns.disable(AdaptiveLns.Kind.ROUTES).disable(AdaptiveLns.Kind.RELATED);
    }
    if (linearRelaxation != null && !"0".equals(options.freeConfig("lns-rins", "1"))) {
      LinearRelaxation r = linearRelaxation;
      IntVar[] lv = vars.toArray(new IntVar[0]);
      Map<IntVar, Integer> columnOf = new IdentityHashMap<>();
      for (int j = 0; j < r.columns(); j++) {
        columnOf.putIfAbsent(r.column(j), j);
      }
      int[] col = new int[lv.length];
      for (int i = 0; i < lv.length; i++) {
        col[i] = columnOf.getOrDefault(lv[i], -1);
      }
      lns.setLpValues(
          i -> {
            int j = col[i];
            if (j < 0) {
              return Double.NaN;
            }
            if (j < r.rootSolutionColumns()) {
              return r.rootSolutionValue(j);
            }
            return j < r.solutionColumns() ? r.solutionValue(j) : Double.NaN;
          });
    } else {
      lns.disable(AdaptiveLns.Kind.RINS);
    }
    String kinds = options.freeConfig("lns-kinds", "");
    if (!kinds.isEmpty()) {
      // the kinds to use, separated by '+', for example random+graph+objective
      Set<String> chosen =
          new java.util.HashSet<>(Arrays.asList(kinds.toUpperCase(Locale.ROOT).split("\\+")));
      for (AdaptiveLns.Kind k : AdaptiveLns.Kind.values()) {
        if (!chosen.contains(k.name())) {
          lns.disable(k);
        }
      }
    }
    return lns;
  }

  private static String lnsStatistics(AdaptiveLns lns) {
    if (lns == null) {
      return "";
    }
    return "\n%%%mzn-stat: lnsRuns="
        + lns.runs()
        + "\n%%%mzn-stat: lnsImproved="
        + lns.improved()
        + "\n%%%mzn-stat: lnsNeighbourhoods=\""
        + lns.statistics()
        + "\"";
  }

  private boolean useFreeSearchEngine(Var costVar) {
    return options.freeSearch()
        && options.newFreeSearchEngine()
        && singleSearch
        && defaultSearch
        && relaxVars == null
        && (costVar == null || costVar instanceof IntVar);
  }

  // the cost variables of objective presolve, searched first under free search; null if none
  private IntVar[] objectiveCosts;
  private boolean objectiveMinimized;

  /**
   * The annotation that free search alternates with, preceded by the cost variables of objective
   * presolve, cheapest value first (largest when maximising). On jp-encoding data1000 (60 s, --lcg
   * -f) the search then reaches 36,011 instead of 40,489 (optimum 35,931): each byte takes its
   * cheapest encoding unless that is infeasible, so the first solutions are already good.
   */
  private SelectChoicePoint<? extends Var> withObjectiveCosts(
      SelectChoicePoint<? extends Var> annotated) {
    if (objectiveCosts == null || objectiveCosts.length == 0) {
      return annotated;
    }
    SelectChoicePoint<IntVar> costs =
        new SimpleSelect<>(
            objectiveCosts, null, objectiveMinimized ? new IndomainMin<>() : new IndomainMax<>());
    return annotated == null ? costs : new SequenceSelect(List.of(costs, annotated));
  }

  // the solution-based phase saving of free search, which takes the solution of local search
  private final List<IndomainLastSolution> phaseSavers = new ArrayList<>();

  // the local search run before free search, or null
  private LocalSearch localSearch;

  /**
   * The work of local search (evaluations of constraints and steps) that counts as one millisecond
   * of the virtual clock (system property {@code jacop.virtualClock.lsWorkPerMs}).
   */
  static final long VIRTUAL_LS_WORK_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.lsWorkPerMs", 2000));

  /**
   * Runs local search before free search when --free-config ls gives it a share of the time (ls-max
   * caps it in milliseconds). Its solutions are checked in the store; for optimisation each better
   * one is printed as it is found. The best becomes the hint of free search's phase saving, and the
   * first run of free search follows it, so free search starts from that solution.
   */
  private void localSearchPhase(
      Var costVar, DefaultSearchVars searchVars, Portfolio.Worker worker, FreeSearch.Builder fs) {
    if (runLocalSearch(costVar, searchVars, worker, false) == null) {
      return;
    }
    IntVar[] hinted = hintedVariables();
    int[] values = localSearch.getSolution(hinted);
    if (values == null) {
      return;
    }
    for (IndomainLastSolution saver : phaseSavers) {
      saver.hint(hinted, values);
    }
    fs.mainBranchingFirst(true);
  }

  /**
   * The time the check of the model's own lex-leader constraints may take: at most 10 s, and a
   * twentieth of the time left (flener_et_al_15_350_100 of opd takes 3 s for 363 of them). Under
   * the virtual clock the check counts its steps ({@link SymmetryBreaking#LEX_STEP_NANOS}) and gets
   * a twentieth of the whole time-out: on the wall clock a loaded machine cut it short and local
   * search ran without the model's lex-leader constraints (flener_et_al_15_350_100 at -t 90000 -f:
   * 25, or 45 under load).
   */
  private long modelLexCheck() {
    long check = 10_000_000_000L;
    if (options.getTimeOut() > 0 && CdclSolver.VIRTUAL_CLOCK) {
      check = Math.min(check, options.getTimeOut() * 1_000_000L / 20);
    } else if (options.getTimeOut() > 0) {
      check = Math.min(check, options.getRemainingTimeOut() * 1_000_000L / 20);
    }
    return check;
  }

  // the share of the time left for the scheduling search that runs without ls
  private static final double AUTO_LS_SHARE = 0.5;

  /**
   * Runs local search when --free-config ls gives it a share of the time left (ls-max caps it in
   * milliseconds), or the scheduling search alone on a disjunctive scheduling model without ls.
   * Solutions of optimisation, and of satisfaction when asked, are printed as they are found.
   *
   * @return the local search when it found a solution, otherwise null
   */
  private LocalSearch runLocalSearch(
      Var costVar, DefaultSearchVars searchVars, Portfolio.Worker worker, boolean printSatisfied) {
    String given = options.freeConfig("ls", null);
    // without ls, a disjunctive scheduling model whose cost is the makespan still gets the
    // critical-path tabu search alone (ls-auto=0 turns that off); not in portfolio workers
    boolean auto =
        given == null
            && worker == null
            && costVar instanceof IntVar
            && !"0".equals(options.freeConfig("ls-auto", "1"));
    // the task starts are decision variables: only their constraints are looked at
    boolean schedule =
        auto
            && (ScheduleResources.hasResource(searchVars.getIntVars())
                || ScheduleResources.hasPermutation(searchVars.getIntVars()));
    // or the model's own lex-leader constraints are a symmetry of it: local search leaves them to
    // the canonicalizer, where free search with them finds poor solutions (opd 2017
    // flener_et_al_15_350_100: 30, ls 25, best 24); ls-lex=0 turns that off
    if (auto
        && !schedule
        && !(symmetry != null
            && symmetry.hasModelLex()
            && !"0".equals(options.freeConfig("ls-lex", "1"))
            && !"0".equals(options.freeConfig("ls-sym", "1"))
            && symmetry.canonicalizerWithModelLex(modelLexCheck()) != null
            && symmetry.modelLexForLs() > 0)) {
      return null;
    }
    double share = auto ? AUTO_LS_SHARE : Double.parseDouble(given == null ? "0" : given);
    if (share <= 0 || (costVar != null && !(costVar instanceof IntVar))) {
      return null;
    }
    long budget = Long.parseLong(options.freeConfig("ls-max", "0"));
    if (options.getTimeOut() > 0) {
      // at least a millisecond: a time limit of 0 is none, and the time left is a millisecond once
      // the time-out has passed, so the local search ran until its patience ran out; under the
      // virtual clock a share of the whole time-out, as for LCG: the time left on the wall clock
      // depends on how long reading the model took
      long part =
          Math.max(
              1,
              (long)
                  (share
                      * (CdclSolver.VIRTUAL_CLOCK
                          ? options.getTimeOut()
                          : options.getRemainingTimeOut())));
      budget = budget > 0 ? Math.min(budget, part) : part;
    } else if (budget <= 0) {
      budget = 10_000;
    }
    List<IntVar> order = new ArrayList<>(Arrays.asList(searchVars.getIntVars()));
    order.addAll(Arrays.asList(searchVars.getBoolVars()));
    LocalSearch.Builder b =
        LocalSearch.builder(store)
            .order(order.toArray(new IntVar[0]))
            .defined(dictionary.definedVariables)
            // the block sums of sums split under LCG: a move changes the whole sum at once
            .substituted(splitSums())
            .timeLimit(Duration.ofMillis(budget))
            // under the virtual clock the time limit and the patience count work, so that the
            // search stops at the same step whatever the load
            .virtualClock(CdclSolver.VIRTUAL_CLOCK ? VIRTUAL_LS_WORK_PER_MS : 0)
            .patience(
                Duration.ofMillis(
                    Long.parseLong(options.freeConfig("ls-patience", auto ? "5000" : "1000"))))
            .scheduleOnly(schedule)
            .relativePatience(
                schedule ? Double.parseDouble(options.freeConfig("ls-patience-factor", "2")) : 0,
                Duration.ofMillis(Long.parseLong(options.freeConfig("ls-patience-min", "500"))))
            .jump(!"walk".equals(options.freeConfig("ls-moves", "fj")))
            .permutations(!"0".equals(options.freeConfig("ls-perm", "1")))
            .scheduling(scheduleKinds(options.freeConfig("ls-sched", "ns+n4")))
            // the redundant constraints of the detectors only add propagation
            .skipImplied(!"0".equals(options.freeConfig("ls-implied", "1")))
            // the columns of a table with a key column (a row lookup) follow the key
            .tableKeys(!"0".equals(options.freeConfig("ls-keys", "1")))
            // the cells of a matrix only element constraints look up follow them
            .follow(!"0".equals(options.freeConfig("ls-follow", "1")))
            // the seed of -r, so that runs repeat and portfolio threads do not share a generator
            .seed(options.getRandomSeed());
    if (symmetry != null && !"0".equals(options.freeConfig("ls-sym", "1"))) {
      // solutions are moved onto symmetric ones that the symmetry breaking constraints accept
      // with the model's own lex-leader constraints whose symmetry holds
      SymmetryCanonicalizer canonical = symmetry.canonicalizerWithModelLex(modelLexCheck());
      if (!canonical.constraints().isEmpty()) {
        b.symmetry(canonical.constraints(), canonical);
      }
    }
    if (costVar instanceof IntVar c) {
      // after LCG gave way, this local search starts afresh: it must beat the solutions printed
      // already (ta21 under -f ls=0.1 printed 2009, then 2018)
      b.minimize(c)
          .onSolution(
              ls -> {
                if (c.value() < bestPrintedCost.get()) {
                  printSolution();
                }
              });
      b.sharedBound(
          () ->
              worker == null
                  ? bestPrintedCost.get()
                  : Math.min(bestPrintedCost.get(), worker.sharedBound()));
    } else if (printSatisfied) {
      b.onSolution(ls -> printSolution());
    }
    if (!sat.collectedClauses().isEmpty()) {
      // under --lcg the clauses go to the SAT solver, not to the store
      List<Constraint> clauses = new ArrayList<>();
      for (IntVar[][] clause : sat.collectedClauses()) {
        clauses.add(new BoolClause(clause[0], clause[1]));
      }
      b.extraConstraints(clauses);
    }
    if (!rootFixpoint()) {
      return null;
    }
    localSearch = b.build();
    if (worker != null) {
      worker.onStop(localSearch::stop);
    }
    assert propagated() : "local search opens a level with propagation queued";
    LocalSearch.Status status = localSearch.solve();
    if (options.debug()) {
      IO.println("% " + localSearch + " " + status);
    }
    return status == LocalSearch.Status.SATISFIED ? localSearch : null;
  }

  // the scheduling neighbourhoods of local search named by ls-sched (ns, n1, n4 joined by +; 0 off)
  private static int scheduleKinds(String spec) {
    int kinds = 0;
    for (String k : spec.split("\\+")) {
      kinds |=
          switch (k.trim()) {
            case "ns" -> LocalSearch.SCHEDULE_NS;
            case "n1" -> LocalSearch.SCHEDULE_N1;
            case "n4" -> LocalSearch.SCHEDULE_N4;
            case "0", "" -> 0;
            default -> throw new IllegalArgumentException("ls-sched: unknown neighbourhood " + k);
          };
    }
    return kinds;
  }

  // the integer variables of the store not fixed at the root, which a solution hint covers
  /** Variables with the values a hint prefers for them. */
  // the cost of the best project schedule, printed before the solver starts
  private int scheduledCost;

  /**
   * The tasks placed by the schedules of the project scheduling heuristic that count as one
   * millisecond of the virtual clock (system property {@code jacop.virtualClock.sgsTasksPerMs}).
   */
  static final long VIRTUAL_SGS_TASKS_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.sgsTasksPerMs", 2000));

  // the project schedule of the cumulative resources, or null
  private ProjectSchedule projectSchedule;
  private long projectScheduleMillis;

  /**
   * Runs the project scheduling heuristic ({@link ProjectSchedule}) when the cost is the makespan
   * of cumulative resources with fixed durations, demands and capacities, not all of them machines:
   * serial schedule generation with forward-backward improvement inside a genetic algorithm. Each
   * better schedule is checked in the store and printed, and the best becomes the first solution of
   * the solver. The genetic algorithm then goes on in slices of sgs-lns schedules (default twenty
   * per task) as a kind of neighbourhood of large neighbourhood search. --free-config sgs=0 turns
   * it off, sgs-share gives the first run its share of the time (default 0.03), sgs-max caps it in
   * milliseconds (default 60000) and sgs-patience is the number of schedules without improvement
   * after which it ends (default 20000).
   *
   * @return the best schedule found, as a hint of all variables, or null
   */
  private Hint projectScheduleHint(IntVar cost, Portfolio.Worker worker) {
    if ("0".equals(options.freeConfig("sgs", "1"))) {
      return null;
    }
    long begin = System.currentTimeMillis();
    ProjectSchedule ps = ProjectSchedule.detect(cost, options.getRandomSeed());
    if (ps == null) {
      return null;
    }
    projectSchedule = ps;
    long budget = Long.parseLong(options.freeConfig("sgs-max", "60000"));
    if (options.getTimeOut() > 0) {
      budget =
          Math.min(
              budget,
              (long)
                  (Double.parseDouble(options.freeConfig("sgs-share", "0.03"))
                      * (CdclSolver.VIRTUAL_CLOCK
                          ? options.getTimeOut()
                          : options.getRemainingTimeOut())));
    }
    // under the virtual clock the budget counts the tasks the schedules placed, from here: the
    // detection took part of the wall-clock budget
    LongSupplier clock =
        CdclSolver.VIRTUAL_CLOCK
            ? () -> ps.schedules() * ps.tasks() / VIRTUAL_SGS_TASKS_PER_MS
            : System::currentTimeMillis;
    long deadline = (CdclSolver.VIRTUAL_CLOCK ? clock.getAsLong() : begin) + budget;
    long patience = Long.parseLong(options.freeConfig("sgs-patience", "20000"));
    IntVar[] starts = ps.starts();
    IntVar[] hinted = hintedVariables();
    int[][] best = {null};
    boolean[] stopped = {false};
    if (worker != null) {
      worker.onStop(() -> stopped[0] = true);
    }
    ProjectSchedule.Listener listener =
        new ProjectSchedule.Listener() {
          @Override
          public boolean improved(int[] start, int makespan) {
            int[] values = checkSchedule(starts, start, cost, makespan, hinted);
            if (values == null) {
              // the other constraints reject it, or the cost is not this makespan
              return false;
            }
            best[0] = values;
            scheduledCost = makespan;
            return true;
          }

          @Override
          public boolean stop() {
            return stopped[0] || clock.getAsLong() > deadline;
          }

          @Override
          public long bound() {
            return worker == null
                ? bestPrintedCost.get()
                : Math.min(bestPrintedCost.get(), worker.sharedBound());
          }
        };
    ps.run(listener, patience);
    projectScheduleMillis = System.currentTimeMillis() - begin;
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: sgsTasks="
              + ps.tasks()
              + "\n%%%mzn-stat: sgsResources="
              + ps.resources()
              + "\n%%%mzn-stat: sgsSchedules="
              + ps.schedules()
              + "\n%%%mzn-stat: sgsImprovements="
              + ps.improvements()
              + "\n%%%mzn-stat: sgsRestarts="
              + ps.restarts()
              + "\n%%%mzn-stat: sgsTime="
              + projectScheduleMillis / 1000.0
              + (best[0] == null ? "" : "\n%%%mzn-stat: sgsBest=" + scheduledCost));
    }
    return best[0] == null ? null : new Hint(hinted, best[0]);
  }

  /**
   * Fixes the task starts of a schedule in the store, the cost to the makespan and the other
   * variables to their smallest values with propagation, and prints the solution.
   *
   * @return the values of the hinted variables, or null when the store rejects the schedule
   */
  private int[] checkSchedule(
      IntVar[] starts, int[] start, IntVar cost, int makespan, IntVar[] hinted) {
    int base = store.level;
    try {
      // the root's pending propagation first: run at the level of the check, the first
      // consistency of the constraints is undone with it, which left warehouses cap91 (MaxSAT
      // 2024) without its 7 s proof
      if (!rootFixpoint()) {
        return null;
      }
      assert propagated() : "checkSchedule opens a level with propagation queued";
      store.setLevel(base + 1);
      for (int k = 0; k < starts.length; k++) {
        starts[k].domain.in(store.level, starts[k], start[k], start[k]);
      }
      if (!diveConsistency() || !cost.domain.contains(makespan) || cost.min() != makespan) {
        return null;
      }
      cost.domain.in(store.level, cost, makespan, makespan);
      if (!diveConsistency() || !collectedClausesPropagate()) {
        return null;
      }
      if (!smallestValuesAtOnce(hinted)) {
        for (IntVar x : hinted) {
          if (!x.singleton()) {
            x.domain.in(store.level, x, x.min(), x.min());
            if (!diveConsistency() || !collectedClausesPropagate()) {
              return null;
            }
          }
        }
      }
      int[] values = new int[hinted.length];
      for (int k = 0; k < hinted.length; k++) {
        values[k] = hinted[k].value();
      }
      printSolution();
      return values;
    } catch (FailException e) {
      return null;
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
  }

  /**
   * Fixes every open variable of {@code hinted} to its smallest value at once, at a new level kept
   * on success. This gives the same values as fixing them one at a time with propagation in between
   * whenever it succeeds, since propagation keeps every value of a solution; one at a time costs a
   * pass over all the collected clauses per variable, 14 s for the 16,000 relaxation variables of
   * Security-CPS test61 (MaxSAT Evaluation 2021, 76,000 clauses).
   *
   * @return true when the store and the collected clauses accept the smallest values; false, with
   *     the level removed, otherwise
   */
  private boolean smallestValuesAtOnce(IntVar[] hinted) {
    int base = store.level;
    assert propagated() : "smallestValuesAtOnce opens a level with propagation queued";
    store.setLevel(base + 1);
    boolean accepted = false;
    try {
      for (IntVar x : hinted) {
        if (!x.singleton()) {
          x.domain.in(store.level, x, x.min(), x.min());
        }
      }
      accepted = diveConsistency() && collectedClausesPropagate();
    } catch (FailException e) {
      accepted = false;
    }
    if (!accepted) {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
    return accepted;
  }

  /**
   * Unit propagation, with the store's propagation after each round, of the clauses kept for the
   * LCG solver: under --lcg the Boolean constraints are not in the store until the solver takes
   * them, so a schedule checked in the store alone could break them.
   *
   * @return false when a clause is false
   */
  private boolean collectedClausesPropagate() {
    List<IntVar[][]> clauses = sat.collectedClauses();
    boolean changed = !clauses.isEmpty();
    while (changed) {
      changed = false;
      for (IntVar[][] clause : clauses) {
        IntVar unit = null;
        int value = 0;
        int open = 0;
        boolean satisfied = false;
        for (int side = 0; side < 2 && !satisfied; side++) {
          int wanted = side == 0 ? 1 : 0;
          for (IntVar x : clause[side]) {
            if (x.singleton(wanted)) {
              satisfied = true;
              break;
            }
            if (x.domain.contains(wanted)) {
              open++;
              unit = x;
              value = wanted;
            }
          }
        }
        if (satisfied) {
          continue;
        }
        if (open == 0) {
          return false;
        }
        if (open == 1) {
          unit.domain.in(store.level, unit, value, value);
          changed = true;
        }
      }
      if (changed && !diveConsistency()) {
        return false;
      }
    }
    return true;
  }

  /**
   * Lets the genetic algorithm of the project schedule go on in slices from the best solution of
   * the search, as a kind of neighbourhood whose runs fix the task starts of a better schedule.
   */
  private void addScheduleProposer(AdaptiveLns lns) {
    if (lns == null || projectSchedule == null) {
      return;
    }
    ProjectSchedule ps = projectSchedule;
    long slice =
        Long.parseLong(
            options.freeConfig("sgs-lns", Long.toString(Math.max(1000, 20L * ps.tasks()))));
    if (slice > 0) {
      // the slice stops at the time-out too; under a virtual clock its budget alone ends it
      boolean wall = !CdclSolver.VIRTUAL_CLOCK && !FreeSearch.VIRTUAL_CLOCK;
      lns.setProposer(
          ps.starts(),
          incumbent -> ps.improve(incumbent, slice, () -> wall && options.timeOutPassed()));
    }
  }

  // the MaxSAT reading of the model and its local search, or null
  private MaxSatModel maxSat;
  private MaxSatLocalSearch maxSatSearch;
  private long maxSatMillis;
  // the time JaSAT took for a model of the hard clauses the local search did not satisfy
  // (--free-config maxsat-sat=0 turns it off)
  private long maxSatSatMillis;
  private long maxSatProposals;

  /**
   * The flips of MaxSAT local search that count as one millisecond of the virtual clock (system
   * property {@code jacop.virtualClock.flipsPerMs}).
   */
  static final long VIRTUAL_FLIPS_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.flipsPerMs", 1000));

  // the clock of the MaxSAT local search phase, in milliseconds: the wall clock, or under the
  // virtual clock its flips, so that the phase stops at the same flip whatever the load
  private static LongSupplier maxSatClock(MaxSatLocalSearch ls) {
    if (!CdclSolver.VIRTUAL_CLOCK) {
      return System::currentTimeMillis;
    }
    return () -> ls.steps() / VIRTUAL_FLIPS_PER_MS;
  }

  private SymmetryCanonicalizer maxSatCanonical;

  // the values of the 0/1 variables of the MaxSAT model, moved onto a symmetric assignment that
  // the symmetry breaking constraints accept
  private int[] canonical(int[] values) {
    if (maxSatCanonical != null) {
      maxSatCanonical.canonicalize(maxSat.vars, values);
    }
    return values;
  }

  /**
   * Runs MaxSAT local search ({@link MaxSatLocalSearch}) when the model is weighted partial MaxSAT:
   * clauses and a cost that is a weighted sum of 0/1 variables. The best assignment it finds in its
   * share of the time is checked in the store and printed, and becomes the first solution of the
   * solver; the search then goes on from the best solution of the solver as a kind of
   * neighbourhood. --free-config maxsat=0 turns it off, maxsat-share gives the first run its share
   * of the time (default 0.05), maxsat-max caps it in milliseconds (default 60000), and the run
   * ends early when it found nothing better in the last half of its time, or, after maxsat-patience
   * milliseconds (default 3000, or half its time when shorter) without an assignment of the hard
   * clauses, when the fewest hard clauses falsified did not fall in the last half of its time.
   *
   * @return the best assignment, as a hint of the 0/1 variables, or null
   */
  private Hint maxSatHint(IntVar cost, Portfolio.Worker worker) {
    if ("0".equals(options.freeConfig("maxsat", "1"))) {
      return null;
    }
    long begin = System.currentTimeMillis();
    // symmetry breaking constraints are left out, and solutions mapped onto ones they accept
    SymmetryCanonicalizer canonical = symmetry == null ? null : symmetry.canonicalizer();
    Set<Constraint> ignored = Collections.newSetFromMap(new IdentityHashMap<>());
    if (canonical != null && !canonical.constraints().isEmpty()) {
      ignored.addAll(canonical.constraints());
      maxSatCanonical = canonical;
    }
    MaxSatModel model = MaxSatModel.detect(store, sat.collectedClauses(), cost, ignored);
    if (model == null) {
      return null;
    }
    MaxSatLocalSearch ls =
        model
            .search(
                Long.parseLong(options.freeConfig("maxsat-bound", "1000")), options.getRandomSeed())
            .hardStep(Long.parseLong(options.freeConfig("maxsat-hard", "1")))
            .smoothing(Double.parseDouble(options.freeConfig("maxsat-smooth", "0.001")));
    maxSat = model;
    maxSatSearch = ls;
    long budget = Long.parseLong(options.freeConfig("maxsat-max", "60000"));
    if (options.getTimeOut() > 0) {
      // under the virtual clock a share of the whole time-out, as for LCG: the time left on the
      // wall clock depends on how long reading the model took
      budget =
          Math.min(
              budget,
              (long)
                  (Double.parseDouble(options.freeConfig("maxsat-share", "0.05"))
                      * (CdclSolver.VIRTUAL_CLOCK
                          ? options.getTimeOut()
                          : options.getRemainingTimeOut())));
    }
    // without an assignment of the hard clauses after this time and no fewer falsified ones in the
    // last half of it, the solver's solutions start the slices
    // 3 s, or half the budget when that is shorter: under the load of three runs side by side, the
    // search of Security-CPS test61 (MaxSAT Evaluation 2021, 76,000 clauses) reached no assignment
    // of the hard clauses in 1 s in about half the runs, and the optimum 16 in 1.5 to 2 s in all
    long feasiblePatience =
        Long.parseLong(
            options.freeConfig("maxsat-patience", Long.toString(Math.min(3000, budget / 2))));
    // hard clauses that fail by unit propagation have no assignment: no local search to wait for
    boolean[] stopped = {model.hardPropagationFails()};
    if (worker != null) {
      worker.onStop(() -> stopped[0] = true);
    }
    ls.start(new boolean[model.lsVars]);
    // the budget and the patience count from here: reading the model and building the search took
    // 1.3 to 2.8 s on security-witness, RBAC role_university and haplotyping-pedigrees (MaxSAT
    // Evaluation 2021, 0.8 to 3.9 million clauses), which used up the patience of 1 s before the
    // first flip, so the search never ran
    LongSupplier clock = maxSatClock(ls);
    long started = clock.getAsLong();
    long deadline = started + budget;
    long best = Long.MAX_VALUE;
    long improvedAt = started;
    // the fewest falsified hard clauses so far, and when they were reached
    int fewestHard = Integer.MAX_VALUE;
    boolean jasat = !"0".equals(options.freeConfig("maxsat-sat", "1"));
    long hardAt = hardSince(jasat, started);
    int[] hintValues = null;
    while (!stopped[0]) {
      long now = clock.getAsLong();
      if (now > deadline
          || (best == Long.MAX_VALUE
              && now - started > feasiblePatience
              && now - hardAt > (now - started) / 2)
          || (best < Long.MAX_VALUE
              && now - started > 200
              && now - improvedAt > (now - started) / 2)) {
        break;
      }
      long found = ls.run(100_000, () -> stopped[0] || clock.getAsLong() > deadline);
      if (found < best) {
        best = found;
        improvedAt = clock.getAsLong();
      }
      if (ls.lowestFalsifiedHard() < fewestHard) {
        fewestHard = ls.lowestFalsifiedHard();
        hardAt = hardSince(jasat, clock.getAsLong());
      }
      if (ls.falsifiedHard() == 0 && ls.cost() == 0) {
        break;
      }
    }
    best = jasatStart(model, ls, clock, stopped, started, deadline, best, jasat);
    if (best < Long.MAX_VALUE && model.cost(best) < bestPrintedCost.get()) {
      int[] values = canonical(model.values(ls.bestAssignment()));
      long expected = model.cost(best);
      if (expected >= Integer.MIN_VALUE && expected <= Integer.MAX_VALUE) {
        hintValues = checkSchedule(model.vars, values, cost, (int) expected, hintedVariables());
        if (hintValues != null) {
          scheduledCost = (int) expected;
        } else if (options.debug()) {
          IO.println("% MaxSAT local search: the store rejected cost " + expected);
        }
      }
    }
    maxSatMillis = System.currentTimeMillis() - begin;
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: maxsatVariables="
              + ls.variables()
              + "\n%%%mzn-stat: maxsatHard="
              + ls.hardClauses()
              + "\n%%%mzn-stat: maxsatSoft="
              + ls.softClauses()
              + "\n%%%mzn-stat: maxsatFlips="
              + ls.steps()
              + "\n%%%mzn-stat: maxsatTime="
              + maxSatMillis / 1000.0
              + "\n%%%mzn-stat: maxsatSatTime="
              + maxSatSatMillis / 1000.0
              + (best == Long.MAX_VALUE ? "" : "\n%%%mzn-stat: maxsatBest=" + model.cost(best)));
    }
    return hintValues == null ? null : new Hint(hintedVariables(), hintValues);
  }

  // the JaSAT start when the local search reached no assignment of the hard clauses (best is
  // Long.MAX_VALUE) and jasat is on; returns the best cost of the local search
  private long jasatStart(
      MaxSatModel model,
      MaxSatLocalSearch ls,
      LongSupplier clock,
      boolean[] stopped,
      long started,
      long deadline,
      long bestSoFar,
      boolean jasat) {
    if (bestSoFar != Long.MAX_VALUE || stopped[0] || !jasat) {
      return bestSoFar;
    }
    // no assignment of the hard clauses by the patience: JaSAT looks for one in the rest of the
    // budget, and the search goes on from it for at least 200 ms, until it finds nothing better
    // in the last half of the time since, and for at most half the time it searched before
    // (hanoi5 of the PB competition 2016: the search reached no assignment of its 13,383 hard
    // clauses in 7 to 15 s, JaSAT finds one of the optimal cost in 0.7 s; on mqc-10tree of the
    // MaxSAT Evaluation 2024 the search went on for 4 s from the JaSAT start of cost 123 and
    // ended far from the optimum 2, which the solver then found in 1 s)
    long askedWall = System.currentTimeMillis();
    // the clock of the local search: JaSAT's own deadline is on the virtual clock of its solver
    long asked = clock.getAsLong();
    boolean[] start = deadline <= asked ? null : model.hardModel(deadline - asked);
    long from = clock.getAsLong();
    maxSatSatMillis = System.currentTimeMillis() - askedWall;
    if (start == null) {
      return bestSoFar;
    }
    ls.start(start);
    long best = ls.bestCost();
    long improvedAt = from;
    long now = from;
    while (!stopped[0]
        && ls.cost() != 0
        && now <= deadline
        && now - from <= (from - started) / 2
        && (now - from <= 200 || now - improvedAt <= (now - from) / 2)) {
      long found = ls.run(100_000, () -> stopped[0] || clock.getAsLong() > deadline);
      if (found < best) {
        best = found;
        improvedAt = clock.getAsLong();
      }
      now = clock.getAsLong();
    }
    return best;
  }

  // the time the fewest falsified hard clauses fell, or long before when JaSAT takes over at the
  // patience, so that the local search stops there
  private static long hardSince(boolean jasat, long now) {
    return jasat ? Long.MIN_VALUE / 4 : now;
  }

  /**
   * Lets MaxSAT local search go on in slices of maxsat-lns flips (default 200000) from the best
   * solution of the search, as a kind of neighbourhood whose runs fix the 0/1 variables to a better
   * assignment.
   */
  private void addMaxSatProposer(AdaptiveLns lns) {
    if (lns == null || maxSat == null) {
      return;
    }
    MaxSatModel model = maxSat;
    MaxSatLocalSearch ls = maxSatSearch;
    long slice = Long.parseLong(options.freeConfig("maxsat-lns", "200000"));
    if (slice <= 0) {
      return;
    }
    lns.setProposer(
        model.vars,
        incumbent -> {
          maxSatProposals++;
          ls.start(model.assignment(incumbent));
          if (ls.falsifiedHard() > 0) {
            return null;
          }
          long from = ls.cost();
          ls.forgetBest();
          long found = ls.run(slice, () -> false);
          return found < from ? canonical(model.values(ls.bestAssignment())) : null;
        });
  }

  // the functional reading of the model and its tabu search, or null
  private FunctionalModel functional;
  private FunctionalTabuSearch functionalSearch;
  private SymmetryCanonicalizer functionalCanonical;
  private Hint tabuHint;

  /**
   * The moves of the tabu search of a functional model that count as one millisecond of the virtual
   * clock (system property {@code jacop.virtualClock.tabuMovesPerMs}).
   */
  static final long VIRTUAL_TABU_MOVES_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.tabuMovesPerMs", 300));

  // the clock of the tabu search of a functional model, in milliseconds: the wall clock, or under
  // the virtual clock the moves it evaluated, so that the search stops at the same step whatever
  // the load
  private static LongSupplier tabuClock(FunctionalTabuSearch ts) {
    if (!CdclSolver.VIRTUAL_CLOCK) {
      return System::currentTimeMillis;
    }
    return () -> ts.evaluations() / VIRTUAL_TABU_MOVES_PER_MS;
  }

  /**
   * Runs tabu search ({@link FunctionalTabuSearch}) when the cost is a function of a few decision
   * variables ({@link FunctionalModel}): every constraint defines one variable from others. The
   * best assignment it finds in its share of the time is checked in the store and printed, and
   * becomes the first solution of the solver; the search then goes on from the best solution of the
   * solver as a kind of neighbourhood. --free-config tabu=0 turns it off, tabu-share gives the
   * first run its share of the time left (default 0.9) and tabu-max caps it in milliseconds; the
   * run ends early once it found nothing better for tabu-stall (default 0.9) of its time and for
   * tabu-generations (default 20) generations of its population. After a hint the core-guided phase
   * of LCG is off and its bound is the cost of the hint, since the tabu search already gives a good
   * upper bound.
   *
   * @return the best assignment, as a hint of the decision variables, or null
   */
  private Hint functionalHint(IntVar cost, Portfolio.Worker worker) {
    if ("0".equals(options.freeConfig("tabu", "1"))) {
      return null;
    }
    long begin = System.currentTimeMillis();
    FunctionalModel model = detectFunctional(cost, options.debug());
    if (options.debug() && model != null) {
      IO.println("% functional model of " + model.vars.length + " decision variables");
    }
    if (model == null) {
      return null;
    }
    FunctionalTabuSearch ts = model.search(options.getRandomSeed());
    if (options.debug()) {
      IO.println("% " + ts);
    }
    long budget = Long.parseLong(options.freeConfig("tabu-max", "0"));
    if (options.getTimeOut() > 0) {
      // under the virtual clock a share of the whole time-out, as for LCG: the time left on the
      // wall clock depends on how long reading the model took
      long part =
          (long)
              (Double.parseDouble(options.freeConfig("tabu-share", "0.9"))
                  * (CdclSolver.VIRTUAL_CLOCK
                      ? options.getTimeOut()
                      : options.getRemainingTimeOut()));
      budget = budget > 0 ? Math.min(budget, part) : part;
    } else if (budget <= 0) {
      budget = 10_000;
    }
    LongSupplier clock = tabuClock(ts);
    // the detection took part of the wall-clock budget; the moves of the virtual clock start here
    long started = CdclSolver.VIRTUAL_CLOCK ? clock.getAsLong() : begin;
    long deadline = started + budget;
    boolean[] stopped = {false};
    if (worker != null) {
      worker.onStop(() -> stopped[0] = true);
    }
    int[] hintValues = null;
    long best = Long.MAX_VALUE;
    long improvedAt = started;
    double stall = Double.parseDouble(options.freeConfig("tabu-stall", "0.9"));
    // and no improvement for this many generations of the population
    long stallSteps =
        Long.parseLong(options.freeConfig("tabu-generations", "20"))
            * ts.populationSize()
            * ts.decisions();
    long improvedStep = 0;
    for (int attempt = 0; attempt < 100 && !ts.start(null); attempt++) {
      // a random assignment outside the domains of the defined variables
    }
    if (ts.best() < Long.MAX_VALUE) {
      functional = model;
      functionalSearch = ts;
      while (!stopped[0]) {
        long now = clock.getAsLong();
        if (now > deadline
            || (now - started > 1000
                && now - improvedAt > stall * (now - started)
                && ts.steps() - improvedStep > stallSteps)) {
          break;
        }
        long found = ts.run(1000, () -> stopped[0] || clock.getAsLong() > deadline);
        if (found < best) {
          best = found;
          improvedAt = clock.getAsLong();
          improvedStep = ts.steps();
          if (options.debug()) {
            IO.println(
                "% tabu search: "
                    + found
                    + " at "
                    + (improvedAt - started)
                    + " ms, "
                    + ts.steps()
                    + " steps");
          }
          if (found < bestPrintedCost.get() && found >= Integer.MIN_VALUE) {
            int[] values = functionalValues(ts.bestValues());
            int[] checked = checkSchedule(model.vars, values, cost, (int) found, hintedVariables());
            if (checked != null) {
              hintValues = checked;
              scheduledCost = (int) found;
            } else if (options.debug()) {
              IO.println("% tabu search: the store rejected cost " + found);
            }
          }
        }
      }
    }
    if (options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: tabuVariables="
              + ts.decisions()
              + "\n%%%mzn-stat: tabuSteps="
              + ts.steps()
              + "\n%%%mzn-stat: tabuWalks="
              + ts.walks()
              + "\n%%%mzn-stat: tabuTime="
              + (System.currentTimeMillis() - begin) / 1000.0
              + (best == Long.MAX_VALUE ? "" : "\n%%%mzn-stat: tabuBest=" + best));
    }
    return hintValues == null ? null : new Hint(hintedVariables(), hintValues);
  }

  /**
   * The functional reading of the model ({@link FunctionalModel}) with the symmetry breaking
   * constraints left to the canonicalizer, or null.
   *
   * @param cost the cost variable
   * @param log whether to print why the model is not functional
   * @return the model, or null
   */
  private FunctionalModel detectFunctional(IntVar cost, boolean log) {
    SymmetryCanonicalizer canonical = symmetry == null ? null : symmetry.canonicalizer();
    Set<Constraint> ignored = Collections.newSetFromMap(new IdentityHashMap<>());
    if (canonical != null && !canonical.constraints().isEmpty()) {
      ignored.addAll(canonical.constraints());
      functionalCanonical = canonical;
    }
    return FunctionalModel.detect(
        store,
        sat.collectedClauses(),
        cost,
        ignored,
        log ? why -> IO.println("% no functional model: " + why) : null);
  }

  // the values of the decision variables, moved onto a symmetric assignment that the symmetry
  // breaking constraints accept
  private int[] functionalValues(int[] assignment) {
    if (functionalCanonical != null) {
      // the constraints may be over defined variables, which the symmetry moves too
      functionalCanonical.canonicalize(functional.all, assignment);
    }
    return functional.values(assignment);
  }

  /**
   * Lets tabu search go on in slices of tabu-lns steps (default 20 per decision variable) from the
   * best solution of the search, as a kind of neighbourhood whose runs fix the decision variables
   * to a better assignment.
   */
  private void addFunctionalProposer(AdaptiveLns lns) {
    if (lns == null || functional == null) {
      return;
    }
    FunctionalModel model = functional;
    FunctionalTabuSearch ts = functionalSearch;
    long slice =
        Long.parseLong(
            options.freeConfig("tabu-lns", Long.toString(Math.max(1000, 20L * ts.decisions()))));
    if (slice <= 0) {
      return;
    }
    lns.setProposer(
        model.vars,
        incumbent -> {
          if (!ts.start(model.assignment(incumbent))) {
            return null;
          }
          long from = ts.cost();
          ts.forgetBest();
          long found = ts.improve(slice, () -> false);
          return found < from ? functionalValues(ts.bestValues()) : null;
        });
  }

  private static final class Hint {
    final IntVar[] vars;
    final int[] values;

    Hint(IntVar[] vars, int[] values) {
      this.vars = vars;
      this.values = values;
    }
  }

  // the outcome of the feasibility pump of --free-config pump=1, or null
  private FeasibilityPump.Result pumpResult;

  /**
   * The rounding of the feasibility pump ({@link FeasibilityPump}) when --free-config pump=1, as a
   * hint for the first run, or null; pump-iterations caps the distance problems (default 200) and
   * pump-max the milliseconds (default a tenth of the time left, at most 30 s). The pump's LP has
   * the convex hulls of the tables over the columns of variables of up to {@link
   * FeasibilityPump#HULL_DOMAIN} values, and its distance leaves out the defined variables.
   */
  private Hint pumpHint() {
    if (!"1".equals(options.freeConfig("pump", "0")) || !rootFixpoint()) {
      return null;
    }
    long start = System.currentTimeMillis();
    long budget = pumpBudget();
    FeasibilityPump pump = FeasibilityPump.of(store, pumpTables(), definedIntVariables());
    if (pump != null) {
      pumpResult =
          pump.runForBudget(
              Integer.parseInt(options.freeConfig("pump-iterations", "200")),
              start,
              budget,
              new Random(options.getRandomSeed()));
    }
    if (options.searchStatistics()) {
      printPumpStatistics(pump, start);
    }
    return pumpResult == null ? null : new Hint(pumpResult.vars(), pumpResult.values());
  }

  // the milliseconds of the feasibility pump: pump-max, else a tenth of the time left, at most 30 s
  private long pumpBudget() {
    long budget = Long.parseLong(options.freeConfig("pump-max", "0"));
    if (budget <= 0) {
      budget =
          options.getTimeOut() > 0 ? Math.min(30_000, options.getRemainingTimeOut() / 10) : 30_000;
    }
    return budget;
  }

  // the rows of the convex hulls of the tables for the feasibility pump
  private List<LinearForm> pumpTables() {
    return dictionary.tables().isEmpty()
        ? List.of()
        : TableCliques.rows(
                dictionary.tables(),
                options.lcg() ? implications(sat.collectedClauses()) : Map.of(),
                FeasibilityPump.HULL_DOMAIN)
            .all();
  }

  // the integer variables that the model defines
  private List<IntVar> definedIntVariables() {
    List<IntVar> defined = new ArrayList<>();
    for (Var v : dictionary.definedVariables) {
      if (v instanceof IntVar x) {
        defined.add(x);
      }
    }
    return defined;
  }

  private void printPumpStatistics(FeasibilityPump pump, long start) {
    IO.println(
        "%%%mzn-stat: pumpTime="
            + (System.currentTimeMillis() - start) / 1000.0
            + "\n%%%mzn-stat: pumpRows="
            + (pump == null ? 0 : pump.rows())
            + "\n%%%mzn-stat: pumpColumns="
            + (pump == null ? 0 : pump.binaryColumns())
            + (pumpResult == null
                ? ""
                : "\n%%%mzn-stat: pumpIterations="
                    + pumpResult.iterations()
                    + "\n%%%mzn-stat: pumpIntegral="
                    + pumpResult.integral()
                    + "\n%%%mzn-stat: pumpDistance="
                    + String.format(Locale.ROOT, "%.2f", pumpResult.distance())
                    + "\n%%%mzn-stat: pumpPivots="
                    + (pump == null ? 0 : pump.pivots())));
  }

  /**
   * The hints of the constraints that give one ({@link SolutionHint}), such as a feasible tree of
   * {@link org.jacop.constraints.graph.ColouredSpanningTreeBound}, or null when there is none or
   * -Dorg.jacop.fz.constraintHints is false. A variable hinted twice keeps its first value.
   */
  private Hint constraintHints() {
    if ("false".equalsIgnoreCase(System.getProperty("org.jacop.fz.constraintHints"))) {
      return null;
    }
    Map<IntVar, Integer> seen = new IdentityHashMap<>();
    List<IntVar> vars = new ArrayList<>();
    List<Integer> values = new ArrayList<>();
    for (Constraint c : store.getConstraints()) {
      if (c instanceof SolutionHint h && h.hintValues() != null) {
        IntVar[] xs = h.hintVariables();
        int[] vs = h.hintValues();
        for (int i = 0; i < xs.length; i++) {
          if (!xs[i].singleton()
              && xs[i].domain.contains(vs[i])
              && seen.putIfAbsent(xs[i], vs[i]) == null) {
            vars.add(xs[i]);
            values.add(vs[i]);
          }
        }
      }
    }
    if (vars.isEmpty()) {
      return null;
    }
    if (options.debug()) {
      IO.println("% constraint hints: " + vars.size() + " variables");
    }
    if (RucopTrace.HINTS) {
      StringBuilder b = new StringBuilder("%% HINTS");
      for (int i = 0; i < vars.size(); i++) {
        b.append(' ').append(vars.get(i).id()).append('=').append(values.get(i));
      }
      RucopTrace.line(b.toString());
    }
    return new Hint(
        vars.toArray(new IntVar[0]), values.stream().mapToInt(Integer::intValue).toArray());
  }

  private IntVar[] hintedVariables() {
    Set<IntVar> all = new LinkedHashSet<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof IntVar x && !x.singleton()) {
        all.add(x);
      }
    }
    // Boolean variables have no store index
    for (Var v : store.variablesHashMap.values()) {
      if (v instanceof IntVar x && !x.singleton()) {
        all.add(x);
      }
    }
    return all.toArray(new IntVar[0]);
  }

  private boolean localSearchFound() {
    return localSearch != null && localSearch.getSolutions() > 0;
  }

  private String localSearchStatistics() {
    if (localSearch == null) {
      return "";
    }
    int[] counts = localSearch.getConstraintCounts();
    return "\n%%%mzn-stat: lsSolutions="
        + localSearch.getSolutions()
        + "\n%%%mzn-stat: lsMoves="
        + localSearch.getMoves()
        + "\n%%%mzn-stat: lsSteps="
        + localSearch.getSteps()
        + "\n%%%mzn-stat: lsRestarts="
        + localSearch.getRestarts()
        + "\n%%%mzn-stat: lsRejected="
        + localSearch.getRejected()
        + "\n%%%mzn-stat: lsCanonicalized="
        + localSearch.getCanonicalized()
        + "\n%%%mzn-stat: lsModelLex="
        + (symmetry == null ? 0 : symmetry.modelLexForLs())
        + "\n%%%mzn-stat: lsConstraints="
        + counts[0]
        + "/"
        + counts[1]
        + "/"
        + counts[2]
        + "\n%%%mzn-stat: lsEvaluations="
        + localSearch.getEvaluations()
        + scheduleStatistics();
  }

  // the disjunctive graph of the scheduling search of local search: tasks/machines/iterations
  private String scheduleStatistics() {
    long[] counts = localSearch.getScheduleCounts();
    long[] flow = localSearch.getFlowShopCounts();
    if (counts[0] == 0 && flow[0] == 0) {
      return "";
    }
    String out = "\n%%%mzn-stat: lsSchedule=" + counts[0] + "/" + counts[1] + "/" + counts[2];
    return flow[0] == 0
        ? out
        : out + "\n%%%mzn-stat: lsFlowShop=" + flow[0] + "/" + flow[1] + "/" + flow[2];
  }

  // dom/wdeg weights are forgotten every this many restarts (0 never); set by executeFreeSearch
  private int flushEvery;

  // the neighbourhoods of large neighbourhood search in the FreeSearch engine, or null
  private AdaptiveLns freeLns;

  /**
   * The branching of the runs that free search of a model without a search annotation takes turns
   * with until its first solution: the integer search variables in the model's order, smallest
   * value first, the objective left to the free search. Dom/wdeg goes first to the variables whose
   * domains bounds made smallest, and on an objective's chain those are the ones next to it: on
   * GolombRuler-a3-32 (XCSP 2026, 32 marks within 1500) the root bound of the objective takes
   * values off the last marks, dom/wdeg fixes the second last mark first, at its least value, and
   * free search found no ruler in 600 s; the marks in order find one in 3 s, as Choco's and ACE's
   * dom/wdeg do over domains that no bound narrowed.
   *
   * @param searchVars the default search variables
   * @param objective the objective when free search fixes it last, or null
   * @return the branching, or null when there are no such variables
   */
  private SelectChoicePoint<? extends Var> inputOrderSelect(
      DefaultSearchVars searchVars, IntVar objective) {
    List<IntVar> vars = new ArrayList<>();
    for (IntVar x : searchVars.getIntVars()) {
      if (x != objective && x.index() >= 0) {
        vars.add(x);
      }
    }
    if (vars.size() < 2) {
      return null;
    }
    // the default search variables are sorted by domain size; the store index is the model's order
    vars.sort(Comparator.comparingInt(IntVar::index));
    return new SimpleSelect<>(vars.toArray(new IntVar[0]), null, new IndomainMin<>());
  }

  // the restarts of free search return to its own root, which the relaxation takes as its root
  // level for the restart solves of org.jacop.lp.rootRecut (LinearRelaxation.searchRoot)
  private void addRelaxationRoot(List<SearchMonitor> monitors, boolean optimisation) {
    LinearRelaxation relaxation = linearRelaxation;
    if (relaxation != null && optimisation) {
      monitors.add(
          new SearchMonitor() {
            @Override
            public void onStart(FreeSearch search) {
              relaxation.searchRoot(store.level);
            }
          });
    }
  }

  /**
   * Runs free search with the FreeSearch engine. It branches on the set variables first, then on
   * the integer and Boolean variables, then on the objective and on the float variables. The
   * settings of --free-config select the heuristics; by default dom/wdeg with last conflict and
   * solution-based phase saving, its weights by conflict history search (CHS, Habet and Terrioux,
   * J. Heuristics 2021) for a satisfaction problem and by failure counts for optimisation, and
   * nogoods learned at each restart. Satisfaction restarts geometrically from 100 failures, growing
   * by 1.5; optimisation from 10 failures, growing by 1.05, starts that sequence again after each
   * solution, forgets the weights every 32 restarts and spends one failure in twenty on probes of
   * the objective near its lower bound.
   */
  private boolean executeFreeSearch(Var costVar) {
    freeSatisfaction = costVar == null;
    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);
    searchVars.defaultVars();
    boolean objectiveLast = "1".equals(options.freeConfig("objective-last", "1"));
    boolean restartOnSolution = "1".equals(options.freeConfig("restart-on-solution", "1"));
    boolean nogoods = "1".equals(options.freeConfig("nogoods", "1"));
    // Optimisation restarts often, as Choco does: geometric(10 failures, growing by 1.05), the
    // sequence started again after each solution, and the dom/wdeg weights forgotten every 32
    // restarts. Satisfaction keeps long runs, which puzzles and proofs of unsatisfiability need.
    boolean optimisation = costVar != null;
    Calculator restarts = restartCalculator;
    // on_restart keeps the restarts of the model, whose runs its built-ins restrict
    boolean onRestart = dictionary.onRestart != null && restartCalculator != null;
    if (!options.restartGiven() && !onRestart) {
      int scale = Integer.parseInt(options.freeConfig("scale", optimisation ? "10" : "100"));
      restarts =
          switch (options.freeConfig("restarts", "geometric")) {
            case "luby" -> new LubyCalculator(scale);
            case "geometric" ->
                new GeometricCalculator(
                    Double.parseDouble(options.freeConfig("base", optimisation ? "1.05" : "1.5")),
                    scale);
            default -> null;
          };
    }
    boolean resetRestarts =
        "1".equals(options.freeConfig("restart-reset", optimisation ? "1" : "0"));
    flushEvery = Integer.parseInt(options.freeConfig("flush", optimisation ? "32" : "0"));

    List<SearchMonitor> monitors = new ArrayList<>();
    List<SelectChoicePoint<? extends Var>> selects = new ArrayList<>();
    IntVar objective = costVar instanceof IntVar c && objectiveLast ? c : null;
    boolean allSolutions = options.getAll() && costVar == null;
    Var[] shown = null;
    if (allSolutions) {
      // solutions are told apart by the output variables, so they are fixed first and the
      // other variables are completed once per solution
      DefaultSearchVars localOutput = new DefaultSearchVars(dictionary);
      localOutput.outputVars();
      Set<Var> outputSet = Collections.newSetFromMap(new IdentityHashMap<>());
      outputSet.addAll(Arrays.asList(localOutput.getSetVars()));
      outputSet.addAll(Arrays.asList(localOutput.getIntVars()));
      outputSet.addAll(Arrays.asList(localOutput.getBoolVars()));
      outputSet.addAll(Arrays.asList(localOutput.getFloatVars()));
      shown = outputSet.toArray(new Var[0]);
      // the output variables that no constraint touches come after the others, as in the
      // search of the outputs (untouchedOutputs): above a failing completion every failure
      // enumerated their values again
      Set<Var> untouched =
          untouchedOutputs(
              localOutput.getIntVars(),
              localOutput.getBoolVars(),
              localOutput.getSetVars(),
              localOutput.getFloatVars(),
              false);
      addFreeSelects(
          selects,
          monitors,
          withoutVars(localOutput.getSetVars(), untouched, SetVar[]::new),
          withoutVars(localOutput.getIntVars(), untouched, IntVar[]::new),
          withoutVars(localOutput.getBoolVars(), untouched, BooleanVar[]::new),
          withoutVars(localOutput.getFloatVars(), untouched, FloatVar[]::new),
          null);
      addFreeSelects(
          selects,
          monitors,
          withoutVars(searchVars.getSetVars(), outputSet, SetVar[]::new),
          withoutVars(searchVars.getIntVars(), outputSet, IntVar[]::new),
          withoutVars(searchVars.getBoolVars(), outputSet, BooleanVar[]::new),
          withoutVars(searchVars.getFloatVars(), outputSet, FloatVar[]::new),
          null);
      if (!untouched.isEmpty()) {
        addFreeSelects(
            selects,
            monitors,
            Arrays.stream(localOutput.getSetVars())
                .filter(untouched::contains)
                .toArray(SetVar[]::new),
            Arrays.stream(localOutput.getIntVars())
                .filter(untouched::contains)
                .toArray(IntVar[]::new),
            Arrays.stream(localOutput.getBoolVars())
                .filter(untouched::contains)
                .toArray(BooleanVar[]::new),
            Arrays.stream(localOutput.getFloatVars())
                .filter(untouched::contains)
                .toArray(FloatVar[]::new),
            null);
      }
    } else {
      // the variables that no constraint touches take any value: branching on them before the
      // others multiplied the tree by their values (a free set of 1..16 above a failing search)
      Set<Var> untouched = untouchedFreeVars(searchVars, costVar);
      DefaultSearchVars touched = searchVars;
      if (!untouched.isEmpty()) {
        touched = new DefaultSearchVars(dictionary);
        touched.setVars = withoutVars(searchVars.getSetVars(), untouched, SetVar[]::new);
        touched.intVars = withoutVars(searchVars.getIntVars(), untouched, IntVar[]::new);
        touched.boolVars = withoutVars(searchVars.getBoolVars(), untouched, BooleanVar[]::new);
        touched.floatVars = withoutVars(searchVars.getFloatVars(), untouched, FloatVar[]::new);
      }
      if (DEFINED_LAST) {
        addDefinedLastSelects(selects, monitors, touched, objective);
      } else {
        addFreeSelects(
            selects,
            monitors,
            touched.getSetVars(),
            touched.getIntVars(),
            touched.getBoolVars(),
            touched.getFloatVars(),
            objective);
      }
      addUntouchedFreeSelects(selects, untouched);
    }
    if (selects.isEmpty()) {
      selects.add(new SimpleSelect<>(new IntVar[0], null, new IndomainMin<>()));
    }

    SequenceSelect free = new SequenceSelect(selects);
    addRelaxationRoot(monitors, optimisation);
    FreeSearch.Builder builder =
        FreeSearch.builder(store, free)
            .restarts(restarts)
            .restartOnSolution(restartOnSolution)
            .resetRestartsOnSolution(resetRestarts)
            .nogoodsFromRestarts(nogoods)
            .allSolutions(options.getAll())
            .onSolution(s -> printSolution());
    if (shown != null) {
      builder.distinctOn(shown);
      printsDistinct = true;
    }
    for (SearchMonitor m : monitors) {
      builder.monitor(m);
    }
    String interleave = options.freeConfig("interleave", "restart");
    // all solutions are found in one run without restarts, which interleaving would give to the
    // annotation
    SelectChoicePoint<? extends Var> annotated =
        "none".equals(interleave) || allSolutions
            ? null
            : withObjectiveCosts(latticeFirst(annotationSelect(annotatedSearch)));
    if (annotated == null
        && optimisation
        && !allSolutions
        && afterSlowLcg()
        && numberSolutions == 0
        && Integer.parseInt(options.freeConfig("first-input", "2")) > 0) {
      annotated = inputOrderSelect(searchVars, objective);
      if (annotated != null) {
        builder.alternationPeriod(Integer.parseInt(options.freeConfig("first-input", "2")));
        // after slow LCG gave way without a solution, one run in first-input fixes the variables
        // in the model's order, until the first solution
        builder.alternateWith(
            new SequenceSelect(List.of(annotated, free)),
            FreeSearch.Alternation.EVERY_RESTART_UNTIL_FIRST_SOLUTION);
      }
    } else if (annotated != null) {
      // free search completes what the annotation leaves unfixed
      builder.alternateWith(
          new SequenceSelect(List.of(annotated, free)),
          "solution".equals(interleave)
              ? FreeSearch.Alternation.UNTIL_FIRST_SOLUTION
              : FreeSearch.Alternation.EVERY_RESTART);
    }
    Portfolio.Worker worker = options.portfolioWorker();
    Hint constraintHint = allSolutions || phaseSavers.isEmpty() ? null : constraintHints();
    if (constraintHint != null) {
      // the first run follows the hints of constraints, unless local search gives a solution
      for (IndomainLastSolution saver : phaseSavers) {
        saver.hint(constraintHint.vars, constraintHint.values);
      }
      builder.mainBranchingFirst(true);
    }
    Hint pumped = allSolutions || phaseSavers.isEmpty() ? null : pumpHint();
    if (pumped != null) {
      // the rounding of the pump replaces the hints of constraints where they meet
      for (IndomainLastSolution saver : phaseSavers) {
        saver.hint(pumped.vars, pumped.values);
      }
      builder.mainBranchingFirst(true);
    }
    if (!allSolutions && !onRestart && !phaseSavers.isEmpty()) {
      localSearchPhase(costVar, searchVars, worker, builder);
    }
    if (lcgHint != null) {
      for (IndomainLastSolution saver : phaseSavers) {
        saver.hint(lcgHinted, lcgHint);
      }
      builder.mainBranchingFirst(true);
    }
    if (options.getTimeOut() > 0 && FreeSearch.VIRTUAL_CLOCK) {
      // the virtual clock counts work only: the time LCG left when it gave way, or the whole
      // time-out, counted in propagations, so that the run repeats whatever the load
      long left =
          slowLcg != null
              ? Math.max(1, (slowLcg.sat().deadline() - slowLcg.sat().now()) / 1_000_000L)
              : freeFirstMillis > 0 ? freeFirstMillis : options.getTimeOut();
      builder.timeLimit(Duration.ofMillis(left));
    } else if (options.getTimeOut() > 0) {
      // the time left now, not when the search starts: building the neighbourhoods and the
      // search took 2.1 s on ma-path-finding ins_g16_p10_a20, which overran -t by as much
      builder.deadline(
          System.currentTimeMillis()
              + (freeFirstMillis > 0
                  ? Math.min(freeFirstMillis, options.getRemainingTimeOut())
                  : options.getRemainingTimeOut()));
    }
    IntVar[] recorded = freeFirstMillis > 0 ? hintedVariables() : null;
    if (recorded != null) {
      builder.record(recorded);
    }
    if (costVar != null) {
      builder.minimize((IntVar) costVar);
      // refuted probes and nogoods raise the bound at the root between runs
      builder.onBound(
          lower -> {
            if (reportBound(lower)) {
              freeSearch.stop();
            }
          });
      // one failure in twenty goes to runs with the objective at or near its lower bound
      builder.probeObjective(
          Double.parseDouble(options.freeConfig("probe", "0.05")),
          Long.parseLong(options.freeConfig("probe-fails", "100")));
    }
    if (costVar != null && copSlicing && numberSolutions > 0) {
      // the slices improve on the best solution printed, by LCG before and between them
      builder.sharedBound(bestPrintedCost::get);
    } else if (costVar != null
        && ((slowLcg != null && numberSolutions > 0) || localSearchFound())) {
      // free search improves on the best solution printed, by LCG before it gave way or by local
      // search, which may run after LCG gave way and do better than it
      int best = bestPrintedCost.get();
      builder.sharedBound(() -> worker == null ? best : Math.min(best, worker.sharedBound()));
    } else if (worker != null && costVar != null) {
      builder.sharedBound(worker::sharedBound);
      builder.sharedSolution(worker.sharedSolution(dictionary::getVariable));
    }
    if (onRestart) {
      builder.restartHook(dictionary.onRestart);
    } else if (restarts != null && !allSolutions) {
      freeLns = lnsNeighbourhoods(costVar);
      addScheduleProposer(freeLns);
      addMaxSatProposer(freeLns);
      addFunctionalProposer(freeLns);
      if (freeLns != null && lcgHint != null) {
        // the neighbourhoods start from the best solution of LCG, which the store no longer admits:
        // they waited for free search's own first solution, which must improve on it, and on
        // saeling 2026 j0050_m003 free search never improved on LCG's makespan 1454 and made no
        // neighbourhood run in 240 s
        freeLns.solution(lcgHinted, lcgHint);
      }
      if (freeLns != null) {
        // on vehicle routes the neighbourhoods get ten times the work of the other runs, not 0.8:
        // branch and bound over hundreds of successors rarely improves a tour, route and related
        // removal do. CVRPLIB X-n110-k13 and X-n120-k6 (giant tour of the 2015 Challenge model) at
        // 240 s: 45,337 to 37,706 and 58,171 to 50,976 with share 3; at 120 s on X-n110-k13 share
        // 10 with the kinds below gave 24,000-28,000 against 30,000-31,000 with share 3
        String share = freeLns.hasRoutes() ? options.freeConfig("lns-share-routes", "10") : "0.8";
        if (freeLns.hasRoutes() && options.freeConfig("lns-kinds", "").isEmpty()) {
          // nor do the generic neighbourhoods: on X-n110-k13 at 120 s they took 44 % of the runs
          // for 6 of 101 improvements, and the floor of the adaptive scores kept them there; with
          // route and related removal only (and random, which stays) and share 10 the cost went
          // from 37,000-41,000 to 24,000-28,000
          for (AdaptiveLns.Kind k :
              new AdaptiveLns.Kind[] {
                AdaptiveLns.Kind.GRAPH,
                AdaptiveLns.Kind.PROPAGATION,
                AdaptiveLns.Kind.OBJECTIVE,
                AdaptiveLns.Kind.CONSTRAINTS,
                AdaptiveLns.Kind.LINES
              }) {
            freeLns.disable(k);
          }
        }
        builder.lns(
            freeLns,
            Double.parseDouble(options.freeConfig("lns-share", share)),
            Long.parseLong(options.freeConfig("lns-fails", "100")));
      }
    }
    freeSearch = builder.build();
    if (worker != null) {
      worker.onStop(freeSearch::stop);
    }
    if (options.debug()) {
      IO.println("% FreeSearch(" + restarts + ") " + selects);
    }
    if (freeSearchBuildOnly) {
      return false;
    }
    freeSearchStatus = freeSearch.solve();
    if (recorded != null && freeSearch.getSolution() != null) {
      freeFirstVars = recorded;
      freeFirstValues = freeSearch.getSolution();
      freeFirstCost = freeSearch.getCostValue();
    }
    return freeSearch.getSolutions() > 0;
  }

  // the squares among the objective's terms from which it is a balancing objective
  private static final int SQUARED_OBJECTIVE_TERMS =
      Integer.getInteger("org.jacop.fz.squaredObjectiveTerms", 4);

  // with a balancing objective, the time free search without learning runs before LCG, in
  // milliseconds (0 = none), and the best solution it found, which LCG starts from
  private long freeFirstMillis;
  // set while alternateWithoutLearning builds the free search that its slices run
  private boolean freeSearchBuildOnly;
  private IntVar[] freeFirstVars;
  private int[] freeFirstValues;
  private int freeFirstCost;

  /**
   * Runs free search without learning before LCG free search when the objective is a balancing
   * objective, a sum of squares ({@link #squaredObjectiveTerms}), for the share free-first of the
   * time (default 0.1; 0 = off). Its search chooses each value by its bound on the objective
   * (value-impact), which builds balanced loads at once, while LCG's bound literals on a sum of
   * squares say little about which value raises it: at 120 s on XCSP 2023 GBACP-UD05 LCG free
   * search ends at 1,253 to 3,777 and free search without learning at 228 to 333. Free search alone
   * stalls on others where LCG goes on improving (GBACP-UD04 542 from 12 s on, LCG 396), so LCG
   * then starts from free search's best solution. Handing the search back to free search without
   * learning each time LCG stalled lost that again (UD04 469 at 240 s), so LCG keeps it under the
   * usual check of {@link #slowLcgCheck}.
   *
   * @param costVar the cost variable
   * @return true if free search finished the search (an optimum or no solution proved)
   */
  private boolean freeSearchFirst(Var costVar) {
    double share = Double.parseDouble(options.freeConfig("free-first", "0.1"));
    if (share <= 0
        || !options.freeSearch()
        || options.getTimeOut() <= 0
        || options.portfolioWorker() != null
        || options.proof() != null
        || !(costVar instanceof IntVar)
        || squaredObjectiveTerms(costVar) < SQUARED_OBJECTIVE_TERMS) {
      return false;
    }
    if (!"0".equals(options.freeConfig("tabu", "1"))
        && detectFunctional((IntVar) costVar, false) != null) {
      // the tabu search of functional models runs instead (functionalHint): on low autocorrelation
      // binary sequences at 240 s free search first left it 10 % less time and ended worse on 7
      // of 10 XCSP 2025 instances (n = 60: 302 against 238)
      if (options.debug()) {
        IO.println("% free search first: skipped for the tabu search of a functional model");
      }
      return false;
    }
    if (options.getStatistics()) {
      IO.println("%%%mzn-stat: freeFirstSquares=" + squaredObjectiveTerms(costVar));
    }
    if (!rootFixpoint()) {
      return false;
    }
    // rucop parity: under the virtual clock a share of the whole time-out, as for local search
    freeFirstMillis =
        Math.max(
            1,
            (long)
                (share
                    * (CdclSolver.VIRTUAL_CLOCK
                        ? options.getTimeOut()
                        : options.getRemainingTimeOut())));
    // the clauses kept for the LCG solver are not in the store: they are posted in a level of
    // their own for the search without learning, and removed with it before LCG starts
    int root = store.level;
    assert propagated() : "freeSearchFirst opens a level with propagation queued";
    store.setLevel(root + 1);
    try {
      for (IntVar[][] clause : sat.collectedClauses()) {
        store.impose(new BoolClause(clause[0], clause[1]));
      }
      executeFreeSearch(costVar);
    } finally {
      freeFirstMillis = 0;
      store.removeLevel(root + 1);
      store.setLevel(root);
    }
    if (options.debug()) {
      IO.println(
          "% free search first: "
              + freeSearch.getSolutions()
              + " solutions, best "
              + (freeFirstValues == null ? "none" : freeFirstCost)
              + ", "
              + freeSearchStatus);
    }
    return freeSearchStatus == FreeSearch.Status.OPTIMAL
        || freeSearchStatus == FreeSearch.Status.UNSATISFIABLE;
  }

  /**
   * Adds the free search selects of {@link #executeFreeSearch} over the variables that no
   * defines_var annotation names, then over the defined ones, which are fixed by then in a model
   * where every defined variable follows from the others.
   */
  private void addDefinedLastSelects(
      List<SelectChoicePoint<? extends Var>> selects,
      List<SearchMonitor> monitors,
      DefaultSearchVars searchVars,
      IntVar objective) {
    IntVar[][] ints = definedLast(searchVars.getIntVars(), false);
    IntVar[][] bools = definedLast(searchVars.getBoolVars(), false);
    if (ints[0].length + bools[0].length == 0) {
      ints = new IntVar[][] {ints[1], ints[0]};
      bools = new IntVar[][] {bools[1], bools[0]};
    }
    addFreeSelects(
        selects,
        monitors,
        searchVars.getSetVars(),
        ints[0],
        Arrays.copyOf(bools[0], bools[0].length, BooleanVar[].class),
        searchVars.getFloatVars(),
        null);
    addFreeSelects(
        selects,
        monitors,
        new SetVar[0],
        ints[1],
        Arrays.copyOf(bools[1], bools[1].length, BooleanVar[].class),
        new FloatVar[0],
        objective);
  }

  /**
   * The free search's branching on the set variables of the default search: input order, smallest
   * element in first, as the default search of JaCoP 4 and Gecode; set-heuristic=afc picks the set
   * of the largest accumulated failure count and degree, the default from 4.10 to 5.0. Set models
   * are often built from interchangeable set variables, such as the days of gardner_dinner (35
   * triples of 15 guests, any two sharing at most one guest): input order builds them one after the
   * other, and solves it in 266 nodes; afc moves between the days and found no solution in 30 s.
   */
  private SelectChoicePoint<SetVar> defaultSetSelect(SetVar[] sets) {
    String heuristic = options.freeConfig("set-heuristic", "input");
    return switch (heuristic) {
      case "input" -> new SimpleSelect<>(sets, null, new IndomainSetMin<>());
      case "afc" -> new SimpleSelect<>(sets, new AfcMaxDeg<>(store), new IndomainSetMin<>());
      default -> throw new IllegalArgumentException("set-heuristic=" + heuristic);
    };
  }

  // whether the plain CP free search solves a satisfaction problem; selects the default heuristic
  private boolean freeSatisfaction = true;

  /**
   * Adds the free search branching on the given variables: the set variables first, then the
   * integer and Boolean variables, then the objective and the float variables. The settings of
   * --free-config select the heuristics.
   */
  private void addFreeSelects(
      List<SelectChoicePoint<? extends Var>> selects,
      List<SearchMonitor> monitors,
      SetVar[] sets,
      IntVar[] ints,
      BooleanVar[] bools,
      FloatVar[] floats,
      IntVar objective) {
    // CHS decides more satisfaction problems; on optimisation it found worse solutions
    String heuristic = options.freeConfig("heuristic", freeSatisfaction ? "chs" : "domwdeg");
    int lastConflict = Integer.parseInt(options.freeConfig("lc", "1"));
    boolean phase = "1".equals(options.freeConfig("phase", "1"));
    if (sets.length > 0) {
      selects.add(defaultSetSelect(sets));
    }
    LinkedHashSet<IntVar> intAndBool = new LinkedHashSet<>(Arrays.asList(ints));
    intAndBool.addAll(Arrays.asList(bools));
    if (objective != null) {
      intAndBool.remove(objective);
      // for maximisation the cost variable is the negation of the objective of the model
      if (objectiveVariable instanceof IntVar o) {
        intAndBool.remove(o);
      }
    }
    IntVar[] vars = intAndBool.toArray(new IntVar[0]);
    Indomain<IntVar> values = new IndomainMin<>();
    int impact = Integer.parseInt(options.freeConfig("impact", "0"));
    if (impact > 0 && costVariable instanceof IntVar cost) {
      // costVariable is minimised; for maximisation it is the negated objective
      IndomainBoundImpact boundImpact = new IndomainBoundImpact(store, cost, false, impact, values);
      if ("first".equals(options.freeConfig("impact-until", "first"))) {
        boundImpact.untilFirstSolution();
      }
      boundImpact.everyRestarts(Integer.parseInt(options.freeConfig("impact-every", "0")));
      monitors.add(boundImpact);
      values = boundImpact;
    }
    if (phase) {
      IndomainLastSolution saving = new IndomainLastSolution(vars, values);
      phaseSavers.add(saving);
      monitors.add(saving);
      values = saving;
    }
    int valueImpact = Integer.parseInt(options.freeConfig("value-impact", "64"));
    if (valueImpact > 0 && costVariable instanceof IntVar cost) {
      // values are chosen by what they cost, as the moves of local search are, and ties keep the
      // value of the last solution; probing takes at most a share of the time, so that proofs of
      // optimality are not slowed much
      IndomainBoundImpact byCost =
          new IndomainBoundImpact(store, cost, false, valueImpact, values)
              .tiesToFallback()
              .timeShare(Double.parseDouble(options.freeConfig("value-impact-time", "0.25")));
      monitors.add(byCost);
      values = byCost;
    }
    if ("afc".equals(heuristic)) {
      if (ints.length > 0) {
        selects.add(new SimpleSelect<>(ints, new AfcMaxDeg<>(store), values));
      }
      if (bools.length > 0) {
        selects.add(new SimpleSelect<>(bools, new AfcMax<>(store), values));
      }
    } else if (vars.length > 0) {
      SelectChoicePoint<IntVar> select;
      if ("rr".equals(heuristic)) {
        // ACE-rr: the heuristics take turns over the runs and all learn from every run
        List<SelectChoicePoint<IntVar>> rotation = new ArrayList<>();
        for (String name : options.freeConfig("rr-set", "cacd;pick;frba").split(";")) {
          rotation.add(conflictHeuristic(name, vars, values));
        }
        select =
            new RoundRobinSelect(rotation, Integer.parseInt(options.freeConfig("rr-runs", "1")));
      } else {
        select = conflictHeuristic(heuristic, vars, values);
      }
      monitors.add((SearchMonitor) select);
      if (lastConflict > 0) {
        LastConflict lc = new LastConflict(select, values, lastConflict);
        monitors.add(lc);
        select = lc;
      }
      selects.add(select);
    }
    if (objective != null) {
      selects.add(new SimpleSelect<>(new IntVar[] {objective}, null, new IndomainMin<>()));
    }
    if (floats.length > 0) {
      selects.add(new SplitSelectFloat<Var>(store, floats, freeFloatChoice()));
    }
  }

  /**
   * The conflict-driven variable heuristic of free search named by --free-config heuristic (or an
   * entry of rr-set): domwdeg, cacd, chs, pick (pick/dom) or frba (frba/dom).
   */
  private SelectChoicePoint<IntVar> conflictHeuristic(
      String name, IntVar[] vars, Indomain<IntVar> values) {
    return switch (name) {
      case "pick" ->
          new PickDom(vars, values, Integer.parseInt(options.freeConfig("pick-mode", "3")));
      case "frba" -> new FrbaDom(vars, values);
      case "cacd" -> new DomWdeg(vars, values, DomWdeg.Weighting.CACD).flushEvery(flushEvery);
      case "chs" -> new DomWdeg(vars, values, DomWdeg.Weighting.CHS).flushEvery(flushEvery);
      case "domwdeg", "wdeg" ->
          new DomWdeg(vars, values, DomWdeg.Weighting.WDEG).flushEvery(flushEvery);
      default -> throw new IllegalArgumentException("heuristic=" + name);
    };
  }

  /**
   * Splits the variables of the default search into those that no defines_var annotation names and
   * the defined ones, each part in the given order. A defined variable is a function of others, so
   * the first part decides the model wherever the defining constraints hold; branching on a defined
   * variable instead fixes a value the others must then reach. On the feedback arc models of XCSP
   * 2026 (Feedback, x a permutation of the nodes, z_k = max(0, x_i - x_j) for each arc, minimise
   * the sum of z) dom/wdeg, smallest value first, chose penalties z: z = 0 orders an arc, and z = v
   * &gt; 0 pins the distance x_i - x_j = v; the dives went 4,000 decisions deep and failed on the
   * all-different over x, and no solution came in 600 s on 1,000 nodes with 3,000 or 5,000 arcs and
   * on 500 nodes with 6,500 arcs. On x alone any assignment is a solution. When every variable is
   * defined and allDefined is true, all of them are in the first part.
   *
   * @param vars the variables, in the order of the default search
   * @param allDefined true to put all variables in the first part when every one is defined
   * @return the variables named by no defines_var annotation, and the defined ones
   */
  private IntVar[][] definedLast(IntVar[] vars, boolean allDefined) {
    Set<Var> defined = Collections.newSetFromMap(new IdentityHashMap<>());
    defined.addAll(dictionary.definedLastVariables());
    List<IntVar> first = new ArrayList<>();
    List<IntVar> last = new ArrayList<>();
    for (IntVar x : vars) {
      (defined.contains(x) ? last : first).add(x);
    }
    if (allDefined && first.isEmpty()) {
      return new IntVar[][] {vars, new IntVar[0]};
    }
    return new IntVar[][] {first.toArray(new IntVar[0]), last.toArray(new IntVar[0])};
  }

  /**
   * The variables of the free search that no constraint of the model touches, before presolve (as
   * {@link #untouchedOutputs}) or among the clauses kept for the LCG solver, and that are not the
   * objective; none when no other variable is left.
   */
  private Set<Var> untouchedFreeVars(DefaultSearchVars searchVars, Var costVar) {
    Set<Var> clauseVars = clauseVariables();
    List<Var> all = new ArrayList<>(Arrays.asList(searchVars.getSetVars()));
    all.addAll(Arrays.asList(searchVars.getIntVars()));
    all.addAll(Arrays.asList(searchVars.getBoolVars()));
    all.addAll(Arrays.asList(searchVars.getFloatVars()));
    Set<Var> untouched = new LinkedHashSet<>();
    boolean other = false;
    for (Var v : all) {
      if (!v.singleton()
          && v != costVar
          && v != costVariable
          && v != objectiveVariable
          && untouchedBeforePresolve.contains(v)
          && !clauseVars.contains(v)) {
        untouched.add(v);
      } else if (!v.singleton()) {
        other = true;
      }
    }
    return other && !fewAssignments(untouched) ? untouched : Set.of();
  }

  /** Adds the branching on the untouched variables at the end of the free search. */
  private void addUntouchedFreeSelects(
      List<SelectChoicePoint<? extends Var>> selects, Set<Var> untouched) {
    SetVar[] sets = untouched.stream().filter(SetVar.class::isInstance).toArray(SetVar[]::new);
    IntVar[] ints = untouched.stream().filter(IntVar.class::isInstance).toArray(IntVar[]::new);
    FloatVar[] floats =
        untouched.stream().filter(FloatVar.class::isInstance).toArray(FloatVar[]::new);
    if (sets.length > 0) {
      selects.add(new SimpleSelect<>(sets, null, new IndomainSetMin<>()));
    }
    if (ints.length > 0) {
      selects.add(new SimpleSelect<>(ints, null, new IndomainMin<>()));
    }
    if (floats.length > 0) {
      selects.add(new SplitSelectFloat<Var>(store, floats, freeFloatChoice()));
    }
  }

  private static <V extends Var> V[] withoutVars(
      V[] vars, Set<Var> excluded, IntFunction<V[]> array) {
    return Arrays.stream(vars).filter(v -> !excluded.contains(v)).toArray(array);
  }

  /**
   * The branching of a search annotation, or null when there is none or it cannot be expressed as a
   * selection (priority search).
   */
  /**
   * The lattice variables of an Aardal-Hurkens-Lenstra reformulation ({@link
   * org.jacop.fz.constraints.LinearSystemDetector}) are searched before the annotation, middle
   * value first, as in their branch and bound.
   */
  private SelectChoicePoint<? extends Var> latticeFirst(SelectChoicePoint<? extends Var> select) {
    List<IntVar> first = new ArrayList<>();
    for (Var v : dictionary.searchFirst()) {
      if (v instanceof IntVar x && !x.singleton()) {
        first.add(x);
      }
    }
    if (first.isEmpty()) {
      return select;
    }
    SelectChoicePoint<IntVar> lattice =
        new SimpleSelect<>(first.toArray(new IntVar[0]), null, new IndomainMiddle<>());
    return select == null ? lattice : new SequenceSelect(List.of(lattice, select));
  }

  private SelectChoicePoint<? extends Var> annotationSelect(SearchItem<T> item) {
    if (item == null || item.type() == null) {
      return null;
    }
    return switch (item.type()) {
      case INT_SEARCH, BOOL_SEARCH -> item.getIntSelect();
      case SET_SEARCH -> item.getSetSelect();
      case FLOAT_SEARCH -> item.getFloatSelect();
      case WARM_START -> item.getWarmStartSelect();
      case SEQ_SEARCH -> {
        List<SelectChoicePoint<? extends Var>> selects = new ArrayList<>();
        for (SearchItem<T> sub : item.getSearchItems()) {
          SelectChoicePoint<? extends Var> s = annotationSelect(sub);
          if (s == null) {
            yield null;
          }
          selects.add(s);
        }
        yield selects.isEmpty() ? null : new SequenceSelect(selects);
      }
      default -> null;
    };
  }

  /**
   * Resolves the cost variable for a given solve expression, trying int first, then float.
   *
   * @param kind the solve kind AST node
   * @return the resolved cost variable
   */
  private Var resolveCostVar(SimpleNode kind) {
    Var cost = getCost((ASTSolveExpr) kind.jjtGetChild(0));
    return cost != null ? cost : getCostFloat((ASTSolveExpr) kind.jjtGetChild(0));
  }

  /**
   * Prints debug output showing the solve kind and search items.
   *
   * @param solveKind the solve kind (0=satisfy, 1=minimize, 2=maximize)
   * @param kind the AST node for the solve expression
   * @param si the search items
   */
  private void printSolveKindDebug(int solveKind, SimpleNode kind, SearchItem<T> si) {
    String solve =
        switch (solveKind) {
          case 0 -> "%% satisfy";
          case 1 -> "%% minimize(" + resolveCostVar(kind) + ") ";
          case 2 -> "%% maximize(" + resolveCostVar(kind) + ") ";
          default -> throw new RuntimeException("Internal error in " + getClass().getName());
        };
    IO.println(solve + " : " + si);
  }

  @SuppressWarnings("unchecked")
  private boolean executeRestartSearch(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, Var costVar, String solveType) {
    if (options.debug()) {
      IO.print("% RestartSearch(" + restartCalculator + "), ");
      label.setSelectChoicePoint(select);
      IO.print(" " + solveType + (costVar != null ? " (" + costVar + ") " : " "));
      printSearch(label);
    }
    stopInPortfolio();
    importBoundInPortfolio(label, costVar);
    rs =
        new RestartSearch<>(
            store, label, select, restartCalculator, costVar != null ? (T) costVar : null);
    rs.setRestartsLimit(options.getRestartLimit());
    setSearchTimeout(rs);
    if (relaxVars != null) {
      rs.setRelaxAndReconstruct(relaxVars, probability);
    }
    if (dictionary.onRestart != null) {
      rs.setRestartHook(dictionary.onRestart);
    }
    // the runs of a hook or of relax and reconstruct are levels of their own: the root's pending
    // propagation would go with the first
    if ((relaxVars != null || dictionary.onRestart != null) && !rootFixpoint()) {
      return false;
    }
    return rs.labeling();
  }

  /**
   * In a portfolio thread, a depth-first search is stopped through its store: propagation fails
   * from then on, as at a time-out, and what the search then reports is ignored.
   */
  private void stopInPortfolio() {
    Portfolio.Worker worker = options.portfolioWorker();
    if (worker != null) {
      worker.onStop(store::interrupt);
    }
  }

  /**
   * In a portfolio thread, a depth-first search and its sub-searches take the objective value of
   * the best solution of the portfolio as their bound.
   */
  private void importBoundInPortfolio(Search<? extends Var> search, Var costVar) {
    Portfolio.Worker worker = options.portfolioWorker();
    if (worker == null || costVar == null) {
      return;
    }
    if (search instanceof DepthFirstSearch<? extends Var> dfs) {
      dfs.setSharedBound(worker::sharedBound);
      for (Search<? extends Var> child : subSearches(dfs)) {
        importBoundInPortfolio(child, costVar);
      }
    }
  }

  // -Dorg.jacop.fz.lpProbe=ms: a fixed search whose root linear relaxation is large first runs for
  // this long without the relaxation; if it has not finished, it starts again from the root with
  // the
  // relaxation, which is then solved at the root as without the probe (0: off). nside MEDIUM_5_3 of
  // the 2026 Challenge: 1.3 s of root LP and cut rounds, and 391 nodes of search, 0.04 s, without
  // it
  private final long lpProbeMs = Long.getLong("org.jacop.fz.lpProbe", 200);

  // -Dorg.jacop.fz.lpProbeSize=n: the smallest tableau of the first solve (rows times rows and
  // columns, LinearRelaxation.rootTrialSize) that the probe waits for; below it the root solve is
  // cheap, and a restart costs more than it saves (multiple-constant-multiplication XU07_28)
  private final long lpProbeSize = Long.getLong("org.jacop.fz.lpProbeSize", 1_000_000);

  // -Dorg.jacop.fz.freeLpProbe=false: free search solves a large root relaxation at once, without
  // the search of org.jacop.fz.lpProbe before it
  private static final boolean FREE_LP_PROBE =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.freeLpProbe", Boolean.TRUE.toString()));

  // the relaxation is suspended until the probe ends
  private boolean lpProbing;

  // whether the search of the probe can run: a single depth-first search with nothing that needs
  // its own run structure (not a thread of a split depth-first search, which takes cubes)
  private boolean probeTakes(Var costVar) {
    return options.runSearch()
        && !"1".equals(options.freeConfig("dfs-split", "0"))
        && dictionary.onRestart == null
        && restartCalculator == null
        && !(costVar == null && options.getAll());
  }

  private String lpProbeState(LinearRelaxation r) {
    if (lpProbeMs == 0) {
      return "off";
    }
    if (lpProbeFinished) {
      return "finished";
    }
    return r.solved() ? "solved" : "unsolved";
  }

  private void resumeRelaxation() {
    lpProbing = false;
    linearRelaxation.suspend(false);
    store.addChanged(linearRelaxation);
  }

  /**
   * Free search first runs a solver of its own for org.jacop.fz.lpProbe ms without the relaxation:
   * its answer when it finishes. Otherwise the solver hands the store back, the relaxation is
   * resumed, and free search starts as without the probe, from the probe's best solution (in
   * lcgHinted and lcgHint). Free search takes choices at its start from the solved relaxation (the
   * guide of its solution, the schedule of the core-guided phase from the root bound, the rate of
   * conflicts that hands slow learning over to search without it): a relaxation that joined the
   * running search after the probe changed them, mapping mesh3x3_mpeg_2 (2015) took 27-70 s instead
   * of 6-7 s and lot-sizing pigment15a took the guide of the relaxation's solution.
   *
   * @return the probe's answer, or UNKNOWN when it did not finish
   */
  private int freeLpProbe(Var costVar) {
    if (!rootFixpoint()) {
      return CdclSolver.UNSAT;
    }
    // the probe's prunings, such as its objective bound, are undone when it does not finish
    int level = store.level;
    assert propagated() : "freeLpProbe opens a level with propagation queued";
    store.setLevel(level + 1);
    LcgSolver probe = new LcgSolver(store);
    // solutions printed before the probe (the annotation's first slice, free search first)
    int solutionsBefore = numberSolutions;
    probe.setSeed(options.getRandomSeed());
    probe.setUnusedVariables(lcgUnusedVariables());
    probe.setUnusedVariables(
        dictionary.binaryEqAliases.stream().filter(x -> x.dom().sizeConstraints() == 0).toList());
    probe.setUnusedVariables(unconstrainedAliases());
    for (IntVar[][] clause : sat.collectedClauses()) {
      probe.addClause(clause[0], clause[1]);
    }
    if (costVar instanceof IntVar cost) {
      // free search may have printed better solutions before (freeSearchFirst)
      probe.onSolution(
          () -> {
            if (cost.value() < bestPrintedCost.get()) {
              printSolution();
            }
          });
    } else {
      probe.onSolution(this::printSolution);
    }
    if (costVar instanceof IntVar) {
      probe.onBound(
          lower -> {
            if (reportBound(lower)) {
              probe.stop();
            }
          });
    }
    probe.sat().setDeadline(probe.sat().now() + lpProbeMs * 1_000_000L);
    lcg = probe;
    int answer;
    try {
      answer = costVar == null ? probe.solve() : probe.minimize((IntVar) costVar);
    } finally {
      lcg = null;
    }
    if (answer != CdclSolver.UNKNOWN || gapReached()) {
      lcg = probe;
      lpProbing = false;
      lpProbeFinished = true;
      linearRelaxation.suspend(false);
      return answer;
    }
    probe.detach();
    store.removeLevel(level + 1);
    store.setLevel(level);
    // only a solution of the probe itself is a hint, whose cost lcgLastCost holds and which
    // bounds the search: after a slice of the annotation's search before it, the bound was the
    // initial 0, and LCG proved the slice's solution optimal at once (ff13 85 instead of 4)
    if (numberSolutions > solutionsBefore) {
      List<IntVar> hinted = new ArrayList<>();
      List<Integer> values = new ArrayList<>();
      for (IntVar x : hintedVariables()) {
        if (probe.hasValue(x)) {
          hinted.add(x);
          values.add(probe.value(x));
        }
      }
      lcgHinted = hinted.toArray(new IntVar[0]);
      lcgHint = values.stream().mapToInt(Integer::intValue).toArray();
    }
    resumeRelaxation();
    return CdclSolver.UNKNOWN;
  }

  /** The fixed search, first for a short time without the relaxation (org.jacop.fz.lpProbe). */
  @SuppressWarnings("unchecked")
  private boolean executeProbeSearch(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, Var costVar, String solveType) {
    if (options.debug()) {
      IO.print("% probe of " + lpProbeMs + " ms without the relaxation, ");
      label.setSelectChoicePoint(select);
      IO.print(" " + solveType + (costVar != null ? " (" + costVar + ") " : " "));
      printSearch(label);
    }
    ProbeCalculator calculator =
        new ProbeCalculator(store, lpProbeMs * 1_000_000L, this::resumeRelaxation);
    rs =
        new RestartSearch<>(store, label, select, calculator, costVar != null ? (T) costVar : null);
    setSearchTimeout(rs);
    linearRelaxation.rememberSearchStart();
    calculator.start();
    boolean found = rs.labeling();
    if (lpProbing) {
      // the probe finished the search: the relaxation was never solved
      linearRelaxation.suspend(false);
      lpProbing = false;
      lpProbeFinished = true;
    }
    return found;
  }

  // whether the probe finished the search
  private boolean lpProbeFinished;

  /**
   * The work stealing of a portfolio thread with {@code --free-config dfs-split=1}: a {@link
   * DfsSplit} on the portfolio's tree of depth-first searches, or null when the thread searches the
   * whole tree (not in a portfolio, a search with its own exit listener such as LDS, or symmetry
   * breaking that differs from the other threads').
   */
  private DfsSplit<T> dfsSplit(DepthFirstSearch<T> label, SelectChoicePoint<T> select) {
    Portfolio.Worker worker = options.portfolioWorker();
    if (worker == null
        || !"1".equals(options.freeConfig("dfs-split", "0"))
        || label.getExitChildListener() != null) {
      return null;
    }
    Map<IntVar, String> names = modelVariableNames();
    String added = sharedModel(names);
    org.jacop.jasat.lcg.SharedTree tree = worker.dfsTree();
    if (added == null || !tree.join(added)) {
      FzConsole.printlnErr("%% portfolio: this thread cannot join the split search");
      return null;
    }
    Map<IntVar, Integer> ids = new IdentityHashMap<>();
    int top = -1;
    for (Map.Entry<IntVar, String> e : names.entrySet()) {
      int id = worker.sharedClauses().id(e.getValue());
      ids.put(e.getKey(), id);
      top = Math.max(top, id);
    }
    IntVar[] byId = new IntVar[top + 1];
    for (Map.Entry<IntVar, Integer> e : ids.entrySet()) {
      byId[e.getValue()] = e.getKey();
    }
    return new DfsSplit<>(tree, select, store, ids, byId);
  }

  /**
   * The names of the model's integer variables, the same in every thread of a portfolio: scalar
   * variables by their name, and elements of arrays of variables declared in the model as {@code
   * name[i]} (from 1), unless they have a name of their own.
   */
  private Map<IntVar, String> modelVariableNames() {
    Map<IntVar, String> names = new IdentityHashMap<>();
    for (String name : dictionary.variableTable.keySet()) {
      IntVar x = dictionary.getVariable(name);
      if (x != null) {
        names.putIfAbsent(x, name);
      }
    }
    // in an order every thread shares
    for (String name : new TreeSet<>(dictionary.variableArrayTable.keySet())) {
      IntVar[] xs = dictionary.variableArrayTable.get(name);
      for (int i = 0; i < xs.length; i++) {
        if (xs[i] != null) {
          names.putIfAbsent(xs[i], name + "[" + (i + 1) + "]");
        }
      }
    }
    return names;
  }

  /**
   * Depth-first search on the cubes of the portfolio's tree until the tree is complete; see {@link
   * DfsSplit}. Returns whether this thread found a solution; on a stop or the time-out the search
   * is marked as timed out, so that it does not claim to be complete.
   */
  private boolean executeSplitSearch(DepthFirstSearch<T> label, DfsSplit<T> split, Var costVar) {
    Portfolio.Worker worker = options.portfolioWorker();
    org.jacop.jasat.lcg.SharedTree tree = worker.dfsTree();
    long deadline =
        options.getTimeOut() > 0
            ? System.currentTimeMillis() + options.getRemainingTimeOut()
            : Long.MAX_VALUE;
    label.setExitChildListener(split);
    // the first consistency of a constraint imposed for the search is its root, as in a labeling
    // without split, where it runs at the level the labeling starts from: the linear relaxation
    // keeps root reduced costs and bounds from there, which the level of a cube would make wrong
    // for the other cubes (a multi-knapsack lost its optimum in 2 runs of 10)
    if (!diveConsistency()) {
      if (store.isConsistencyCut()) {
        // stopped at the time-out: the tree is not refuted
        label.timeOutOccured = true;
      } else {
        tree.complete();
      }
      return false;
    }
    boolean found = false;
    while (true) {
      int[] cube = tree.take(() -> worker.isStopped() || System.currentTimeMillis() > deadline);
      if (cube == null) {
        if (!tree.isComplete()) {
          label.timeOutOccured = true;
        }
        return found;
      }
      boolean closed = false;
      try {
        boolean result = false;
        if (split.impose(cube, deadline == Long.MAX_VALUE ? 0 : deadline)) {
          result =
              costVar != null
                  ? label.labeling(store, split, costVar)
                  : label.labeling(store, split);
        } else if (split.cut()) {
          // the cube stopped at the time-out, unrefuted
          label.timeOutOccured = true;
        }
        split.retract();
        found |= result;
        if (label.timeOutOccured || worker.isStopped()) {
          label.timeOutOccured = true;
          return found;
        }
        tree.closed(cube);
        closed = true;
        if (result && costVar == null) {
          tree.complete(); // a solution of a satisfaction problem
          return true;
        }
      } finally {
        if (!closed) {
          tree.release(cube);
        }
      }
    }
  }

  private boolean executeNonRestartSearch(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, Var costVar, String solveType) {
    if (options.debug()) {
      label.setSelectChoicePoint(select);
      IO.print("% " + solveType + (costVar != null ? " (" + costVar + ") " : " "));
      printSearch(label);
    }
    stopInPortfolio();
    importBoundInPortfolio(label, costVar);
    DfsSplit<T> split = dfsSplit(label, select);
    if (split != null) {
      return executeSplitSearch(label, split, costVar);
    }
    trackDistinctOutputs(label);
    if (costVar instanceof IntVar cost) {
      // a node whose subtree is all that is left bounds the solutions not found yet
      label.setLastSubtreeListener(
          () -> {
            if (reportBound(cost.min())) {
              throw new NumberSolutionsReached();
            }
          });
    }
    if (costVar instanceof FloatVar floatCost && FLOAT_BISECTION) {
      return executeFloatBisection(label, select, floatCost);
    }
    if (costVar != null) {
      return label.labeling(store, select, costVar);
    }
    return label.labeling(store, select);
  }

  /**
   * Minimises a float cost, by branch and bound until it crawls and by bisection of the cost range
   * after that. Branch and bound asks each solution only to cost less than the last one, by one
   * float, so on a float objective each solution can improve on the last by a few ulps: the
   * 3-variable linear program mip1 found 16 million solutions in 60 s and was still at a cost of
   * 1e-9 against the optimum 39. So once the search has found {@link #FLOAT_CRAWL} solutions, each
   * further solution must cost at most the middle of [lo, best], where lo is the lowest cost not
   * yet refuted. A search that ends under that bound proves that no solution costs at most the
   * bound, so lo moves above it and the search runs again from the root, until the range is
   * narrower than the precision: the last search then asks for a cost of at most best minus the
   * precision and its end proves best optimal within the precision. A cost far above lo steps down
   * at once ({@link #floatCostBound}). Otherwise, below that many solutions nothing changes: a run
   * from the root under a bound can cost far more than the branch and bound it replaces (box: 15.7
   * million nodes to refute a cost of 50.9 from the root, 38,000 for the whole branch and bound to
   * the optimum 50.94).
   *
   * @param label the search
   * @param select the choice points
   * @param cost the cost, minimised
   * @return true if a solution was found
   */
  private boolean executeFloatBisection(
      DepthFirstSearch<T> label, SelectChoicePoint<T> select, FloatVar cost) {
    // each run is a level of its own: the root's pending propagation would go with the first
    if (!rootFixpoint()) {
      return false;
    }
    double[] lo = {cost.min()};
    // the solutions of the first run so far, and the cost of the last one; no bisection in the
    // first run until it crawls
    int[] solutions = {0};
    double[] last = {Double.NaN};
    // a cost far above any bound known (mip2: 6 solutions in 60 s, the last of 1.7e14 with the
    // optimum 18.6) steps down at once. Each run under a step of the bisection or a far step has a
    // node budget, the nodes so far and at least STEP_NODES: a run from the root under a step can
    // cost more than the whole branch and bound (arbitrage_loops5: z >= 2 not refuted in 90 s, 32
    // solutions of branch and bound to the optimum 1.000000000000003 in 42 s). Out of its budget,
    // branch and bound goes on from the best solution and bisects again once it crawls
    boolean[] farOff = {false};
    boolean[] farRun = {false};
    // the run that checks the optimum within the precision by branch and bound
    boolean verify = false;
    // the nodes left to the verification over all its starts (cluster: each start with a budget
    // of its own ran to the time-out), counted over the label and its child searches: under
    // seq_search(int_search, float_search), or -f with an int variable, the float search is a child
    // and a verification cost the label one node (seqcrawl: 5,000 starts of 1,001 solutions each)
    long verifyLeft = VERIFY_NODES;
    // the nodes of the label and its child searches when the verification run started
    long verifyStart = 0;
    // the best cost at the last gap stop, which proved it optimal within the precision (NaN: none)
    double gapBest = Double.NaN;
    // with a relaxation, its point probes give the solutions to bisect from at once (ex2_1_10
    // under -f: the probe found 49,400 and branch and bound nothing better in 17 s)
    // only with a finite bound to bisect from (mip2, unbounded columns: the points of the
    // relaxation ran off to -1e143)
    // only under free search: the annotated searches of ex2_1_10 (input_order, split) and box prove
    // the optimum in 4 s and 0.8 s by branch and bound to 1000 solutions, and in 59 s and 53 s by
    // bisection from the start; or when the relaxation is the whole model, whose optimum is then at
    // the point of the relaxation (transp1, 61 equations and 100 inequalities: the annotated search
    // found 199,697.9 by the point at the root and then nothing better in 27 s, against the
    // optimum 199,693.06; bisection from the start proves it in 50 nodes)
    boolean[] bisect = {
      FLOAT_BISECT_START
          && (options.freeSearch() || floatRelaxation != null && floatRelaxation.isLinearModel())
          && FLOAT_LP_POINT
          && floatRelaxation != null
          && lo[0] > -1e12
    };
    DoubleUnaryOperator bound =
        best -> {
          if (best != last[0]) {
            last[0] = best;
            bisect[0] |= ++solutions[0] > FLOAT_CRAWL;
          }
          // below best also when the precision is 0.0 (float_search of precision 0.0): a bound
          // of best itself lets the same solution be found again and again
          double next = FloatDomain.previousForMinimization(best);
          return bisect[0] || far(lo[0], best, farOff[0] || !farRun[0])
              ? Math.min(floatCostBound(lo[0], best, gap(best)), next)
              : next;
        };
    label.setFloatCostBound(bound);
    SimpleSolutionListener<T> listener =
        label.getSolutionListener() instanceof SimpleSolutionListener<T> l ? l : null;
    int solutionLimit = listener == null ? -1 : listener.solutionLimit;
    int base = store.level;
    boolean found = false;
    // sampling dives for a search still running after FLOAT_DIVE_START of the time-out
    // (FloatDiveSchedule)
    FloatDiveSchedule dives =
        FLOAT_DIVES && select instanceof SplitSelectFloat<?>
            ? new FloatDiveSchedule(label, select, cost, listener, solutionLimit, base)
            : null;
    while (true) {
      double best = label.getCostValueFloat();
      boolean farStep = !bisect[0] && best != Double.MAX_VALUE && far(lo[0], best, farOff[0]);
      farRun[0] = farStep;
      double limit = best == Double.MAX_VALUE ? Double.MAX_VALUE : bound.applyAsDouble(best);
      if (FLOAT_LP_POINT
          && (bisect[0] || best == Double.MAX_VALUE)
          && floatRelaxation != null
          && select instanceof SplitSelectFloat<?> split
          && pointProbe(
              label, select, cost, split.searchVariables, limit, base, listener, solutionLimit)) {
        found = true;
        if (label.timeOutOccured) {
          break;
        }
        continue;
      }
      int dived = dives == null ? 0 : dives.batch(best);
      if (dived != 0) {
        found |= dived > 0;
        if (dived < 0 || label.timeOutOccured) {
          break;
        }
        continue;
      }
      boolean result = false;
      // the first run stops after FLOAT_CRAWL solutions and a run of the bisection at its first
      // solution, to start again from the root under the next bound: a depth-first search that
      // goes on from where it found a solution stays in its subtree (ackley5, default search: 1001
      // solutions and then none under the middle bound in 18 s; with a restart 0.4 s)
      // a run under a step of the bisection, or far below the best cost, has a node budget
      boolean budget = bisect[0] || farStep || verify;
      if (verify) {
        // the run stops once the label or a child search has spent what is left of the budget
        verifyStart = chainNodes(label);
        setChainNodesOut(label, verifyLeft - 1);
      } else if (budget) {
        label.setNodesOut(label.getNodes() + Math.max(STEP_NODES, label.getNodes()));
      }
      if (dives != null) {
        dives.startRun(budget);
      }
      int stopAt = -1;
      if (listener != null && FLOAT_RESTART) {
        // a cost that can be far below its first solution stops there, to step down within a
        // budget
        boolean step = bisect[0] || farStep || (best == Double.MAX_VALUE && lo[0] < 1 - FAR);
        stopAt = listener.solutionsNo() + (step ? 1 : FLOAT_CRAWL + 1);
        listener.setSolutionLimit(Math.min(stopAt, solutionLimit));
      }
      assert propagated() : "executeFloatBisection opens a level with propagation queued";
      store.setLevel(base + 1);
      try {
        // only the upper bound: with a lower bound too, a run that ends without a solution has to
        // split the boxes whose cost straddles lo down to the precision (box: 3.9 million nodes to
        // refute [25.9, 38.8], 2,800 with no lower bound)
        cost.domain.inMax(store.level, cost, limit);
        result = label.labeling(store, select, cost);
      } catch (FailException _) {
        store.clearChanged();
      }
      store.removeLevel(base + 1);
      store.setLevel(base);
      // a run that found a solution and failed after it, as when it assigns the solution, still
      // found it
      result |= label.getCostValueFloat() < best;
      found |= result;
      long verifySpent = 0;
      if (verify) {
        verifySpent = Math.max(1, chainNodes(label) - verifyStart);
        verifyLeft -= verifySpent;
        setChainNodesOut(label, Long.MAX_VALUE);
      }
      if (dives != null && dives.endRun()) {
        continue;
      }
      if (budget) {
        label.setNodesOut(Long.MAX_VALUE);
        if (label.timeOutOccured && options.timeLeft()) {
          // out of the node budget: branch and bound from the best solution, and bisect again
          // once it crawls
          label.timeOutOccured = false;
          if (verify) {
            // the child search that ran out is not a time-out of the label either
            clearChainTimeOut(label);
            break; // best stays optimal within the precision
          }
          farOff[0] |= farStep;
          bisect[0] = false;
          solutions[0] = 0;
          continue;
        }
      }
      if (label.timeOutOccured) {
        break;
      }
      best = label.getCostValueFloat();
      boolean stopped = stopAt >= 0 && stopAt <= solutionLimit && listener.solutionsNo() == stopAt;
      // a verification that crawls (x >= 0, minimize -x under float_search precision 1e-6: each
      // solution a few floats better) stops at FLOAT_CRAWL solutions: bisection goes on from its
      // best, and the next gap stop starts it again with what is left of its budget
      if (verify && (stopped || solutions[0] > FLOAT_CRAWL)) {
        // a start costs at least FLOAT_CRAWL nodes, so the crawls are few however the nodes are
        // counted
        verifyLeft -= Math.max(0, FLOAT_CRAWL - verifySpent);
        verify = false;
      }
      // a search that does not stop at the solution limit (free search with -a) ran to its end
      if (stopped) {
        // stopped at a solution: bisect from it once the first run crawls, step down from it when
        // its cost is far above lo, and branch and bound from it otherwise
        bisect[0] |= solutions[0] > FLOAT_CRAWL;
        continue;
      }
      if (farStep) {
        // the step is refuted: bisect from it
        bisect[0] = true;
      }
      if (best == Double.MAX_VALUE || !bisect[0]) {
        break; // no solution, or branch and bound to the end
      }
      double end = floatCostBound(lo[0], best, gap(best));
      if (end >= best - gap(best)) {
        if (verifyLeft <= 0) {
          break; // best is optimal within the precision
        }
        // nothing costs best - eps or less, but the gap is relative to |best| and the precision of
        // the annotation may be coarse: under float_search precision 1.0 over another variable,
        // 4.25 was taken as the maximum of x + 2.25 with x in 2..5. Branch and bound from best,
        // each solution one float better, checks the rest of [lo, best]: within VERIFY_NODES
        // nodes it proves the optimum, beyond them best stays optimal within the precision
        gapBest = best;
        verify = true;
        bisect[0] = false;
        farOff[0] = true;
        solutions[0] = 0;
        continue;
      }
      // nothing costs at most end: the lowest cost left is above it
      lo[0] = Math.nextUp(end);
    }
    if (verify || label.getCostValueFloat() == gapBest) {
      // a time-out during the verification, like the end of its budget, leaves best optimal
      // within the precision, as the gap stop proved it (transp1, -t 1100: a time-out after the
      // gap stop at 0.06 s)
      clearChainTimeOut(label);
    }
    label.setFloatCostBound(null);
    if (listener != null) {
      listener.setSolutionLimit(solutionLimit);
    }
    return found;
  }

  /** The nodes of a search and of its child and sub-searches. */
  private static long chainNodes(DepthFirstSearch<?> label) {
    long nodes = label.getNodes();
    // a priority search counts the nodes of its sub-searches and their child searches itself
    List<Search<? extends Var>> subs = subSearches(label);
    if (label instanceof PrioritySearch<?>) {
      subs = label.childSearches == null ? List.of() : Arrays.asList(label.childSearches);
    }
    for (Search<? extends Var> child : subs) {
      if (child instanceof DepthFirstSearch<?> d && d != label) {
        nodes += chainNodes(d);
      }
    }
    return nodes;
  }

  /** Clears the time-out flag of a search and of its child and sub-searches. */
  private static void clearChainTimeOut(DepthFirstSearch<?> label) {
    label.timeOutOccured = false;
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d && d != label) {
        clearChainTimeOut(d);
      }
    }
  }

  /**
   * Stops a search, and each of its child and sub-searches, once it has visited more than the given
   * number of nodes from now on (Long.MAX_VALUE: no limit).
   */
  private static void setChainNodesOut(DepthFirstSearch<?> label, long more) {
    label.setNodesOut(more == Long.MAX_VALUE ? more : label.getNodes() + more);
    for (Search<? extends Var> child : subSearches(label)) {
      if (child instanceof DepthFirstSearch<?> d && d != label) {
        setChainNodesOut(d, more);
      }
    }
  }

  /**
   * Tries the point of the relaxation: under the cost bound, fixes each search variable to its
   * value at the optimum of the relaxation and searches the rest. On a model whose constraints are
   * linear inequalities that point is a solution whenever it is in the domains (Ibex's upper
   * bounding at the vertex of a linear relaxation): ex2_1_10, whose depth-first search found
   * nothing under 277,717 in 13 s, has its optimum 49,318 near the point of the root.
   *
   * @return true when the search found a better solution
   */
  private boolean pointProbe(
      DepthFirstSearch<T> label,
      SelectChoicePoint<T> select,
      FloatVar cost,
      Var[] vars,
      double limit,
      int base,
      SimpleSolutionListener<T> listener,
      int solutionLimit) {
    double before = label.getCostValueFloat();
    boolean result = false;
    assert propagated() : "pointProbe opens a level with propagation queued";
    store.setLevel(base + 1);
    try {
      cost.domain.inMax(store.level, cost, limit);
      if (diveConsistency()) {
        double[] point = new double[vars.length];
        for (int i = 0; i < vars.length; i++) {
          point[i] =
              vars[i] instanceof FloatVar v && v != cost
                  ? floatRelaxation.pointValue(v, store.level)
                  : Double.NaN;
        }
        int fixed = 0;
        for (int i = 0; i < vars.length; i++) {
          if (Double.isNaN(point[i])) {
            continue;
          }
          FloatVar v = (FloatVar) vars[i];
          double g = point[i];
          double tol = 1e-6 * Math.max(1, Math.abs(g));
          // a value at a bound of its domain; a value inside comes from a row the point may miss
          // by the tolerance of the simplex, and is left to the search
          if (g <= v.min() + tol) {
            v.domain.in(store.level, v, v.min(), v.min());
            fixed++;
          } else if (g >= v.max() - tol) {
            v.domain.in(store.level, v, v.max(), v.max());
            fixed++;
          }
        }
        if (fixed == 0) {
          return false;
        }
        // the first solution, within a few nodes
        if (listener != null) {
          listener.setSolutionLimit(listener.solutionsNo() + 1);
        }
        label.setNodesOut((long) label.getNodes() + POINT_PROBE_NODES);
        result = label.labeling(store, select, cost);
      }
    } catch (FailException _) {
      store.clearChanged();
    } finally {
      store.removeLevel(base + 1);
      store.setLevel(base);
      if (listener != null) {
        listener.setSolutionLimit(solutionLimit);
      }
      label.setNodesOut(Long.MAX_VALUE);
      // the node limit stops the search as a time-out does
      if (label.timeOutOccured && options.timeLeft()) {
        label.timeOutOccured = false;
      }
    }
    pointProbes++;
    boolean better = result && label.getCostValueFloat() < before;
    if (better) {
      pointProbeSolutions++;
    }
    return better;
  }

  // sampling dives of a float cost (FloatDive)
  private static final boolean FLOAT_DIVES =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.floatDives", "true"));

  // the share of the time-out after which a float cost that is not optimal yet gets dives
  private static final double FLOAT_DIVE_START =
      Double.parseDouble(System.getProperty("org.jacop.fz.floatDiveStart", "0.1"));

  // the work of the simplex of the float relaxation that counts as one millisecond under the
  // virtual clock, as for the linear relaxation (jacop.virtualClock.lpWorkPerMs)
  private static final long VIRTUAL_FLOAT_LP_WORK_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.lpWorkPerMs", 1_000_000L));

  // the node budget of the first run of branch and bound once the dives started; it doubles each
  // time a run uses it up
  private static final long FLOAT_DIVE_NODES = Long.getLong("org.jacop.fz.floatDiveNodes", 10_000);

  // the dives of the float cost, for the statistics
  private FloatDive floatDive;

  /**
   * Sampling dives ({@link FloatDive}) for a float cost whose search is still running after
   * FLOAT_DIVE_START of the time-out: that run is cut, and from then on runs of branch and bound,
   * each with a doubled node budget, alternate with batches of dives under the bound best - gap.
   * ex6_1_3 (Ibex optim/hard): branch and bound crawled along a flat valley at -0.3243 for 600 s,
   * the dives reach the optimum -0.3525 in its corners, where interval bounds cannot lead a
   * depth-first search. A batch spends as many calls of consistency as the run before it, times a
   * share that halves after each batch that finds nothing; below 1/64 the dives stop and branch and
   * bound runs to its end. A batch spends no more time than that run either: a call of consistency
   * in a dive solves the linear relaxation far more often than one of branch and bound (ex2_1_1: an
   * LP solve every 3.6 calls against every 96), and the dives took three times as long as the runs,
   * 15 s of the 20 s of the proof. A batch that finds a better solution runs again. Not from the
   * start: a run from the root under the bound of a dive's solution near the optimum can take far
   * longer than the branch and bound it replaces (ex6_1_2: 900 nodes in 25 s, against 21,000 nodes
   * in 6 s for the whole proof), and so does a run that starts again after its node budget.
   */
  private final class FloatDiveSchedule {

    private final DepthFirstSearch<T> label;

    private final SelectChoicePoint<T> select;

    private final FloatVar cost;

    private final SimpleSolutionListener<T> listener;

    private final int solutionLimit;

    private final int base;

    // the time left when the dives start, in milliseconds; 0 without a time-out
    private final long diveAt;

    private boolean diving;

    private long nodes = FLOAT_DIVE_NODES;

    private double share = 1;

    // the calls of consistency of the last run of branch and bound
    private long runCalls;

    private long calls;

    // the time of the last run of branch and bound, on clock()
    private long runNanos;

    private long runStart;

    // clock() when the schedule started: under the virtual clock the cut for the dives comes once
    // the search has done FLOAT_DIVE_START of the time-out in work from here
    private final long begin;

    // the consistency listener of the search before the cut of the virtual clock
    private ConsistencyListener beforeCut;

    // the run is cut when the dives start
    private boolean cut;

    // the run has the node budget of the dives
    private boolean run;

    // the last dive failed with the bound at the root
    private boolean rootFailed;

    FloatDiveSchedule(
        DepthFirstSearch<T> label,
        SelectChoicePoint<T> select,
        FloatVar cost,
        SimpleSolutionListener<T> listener,
        int solutionLimit,
        int base) {
      this.label = label;
      this.select = select;
      this.cost = cost;
      this.listener = listener;
      this.solutionLimit = solutionLimit;
      this.base = base;
      this.diveAt =
          options.getTimeOut() > 0 ? (long) (options.getTimeOut() * (1 - FLOAT_DIVE_START)) : 0;
      this.begin = clock();
    }

    /**
     * The clock of the cut and of the time of a batch: System.nanoTime(), or under the virtual
     * clock the work of the search in nanoseconds, the calls of consistency at the rate free search
     * counts them ({@link FreeSearch#VIRTUAL_PROPAGATIONS_PER_MS}) and the work of the simplex of
     * the float relaxation at the rate the linear relaxation counts it ({@link
     * #VIRTUAL_FLOAT_LP_WORK_PER_MS}): a call of consistency in a dive solves the relaxation far
     * more often than one of branch and bound, which the calls alone do not see. The dives then
     * start and stop at the same point whatever the load of the machine.
     *
     * @return the time in nanoseconds
     */
    private long clock() {
      if (!CdclSolver.VIRTUAL_CLOCK) {
        return System.nanoTime();
      }
      long t = store.numberConsistencyCalls * 1_000_000L / FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
      if (floatRelaxation != null) {
        t += (long) (floatRelaxation.work() * 1e6 / VIRTUAL_FLOAT_LP_WORK_PER_MS);
      }
      return t;
    }

    /**
     * Runs a batch of dives once they started.
     *
     * @param best the best cost so far
     * @return 1 if a dive found a better solution, -1 at the time-out, 0 otherwise
     */
    int batch(double best) {
      if (!diving) {
        return 0;
      }
      double limit = best == Double.MAX_VALUE ? Double.MAX_VALUE : best - gap(best);
      if (probe(limit, Math.max(1, (long) (share * runCalls)), (long) (share * runNanos))) {
        share = 1;
        return 1;
      }
      if (label.timeOutOccured) {
        return -1;
      }
      share /= 2;
      diving = share >= 1.0 / 64;
      return 0;
    }

    /**
     * Sets the node budget or the cut of the next run of branch and bound.
     *
     * @param budget the run has a node budget of its own
     */
    void startRun(boolean budget) {
      run = diving && !budget;
      calls = store.numberConsistencyCalls;
      runStart = clock();
      if (run) {
        label.setNodesOut(label.getNodes() + nodes);
      }
      if (CdclSolver.VIRTUAL_CLOCK) {
        // the share of the time-out counts the work of the search, not the wall time left
        long cutAt = begin + (long) (FLOAT_DIVE_START * options.getTimeOut()) * 1_000_000L;
        cut = !diving && share == 1 && diveAt > 0 && runStart < cutAt;
        if (cut) {
          cutAt(cutAt);
        }
        return;
      }
      long left = options.getRemainingTimeOut();
      cut = !diving && share == 1 && diveAt > 0 && left > diveAt;
      if (cut) {
        label.setTimeOutMilliseconds(left - diveAt);
      }
    }

    // under the virtual clock: the run stops at the first node after clock() reaches the cut
    private void cutAt(long cutAt) {
      ConsistencyListener previous = label.getConsistencyListener();
      beforeCut = previous;
      label.setConsistencyListener(
          new ConsistencyListener() {
            @Override
            public boolean executeAfterConsistency(boolean consistent) {
              boolean c =
                  previous == null ? consistent : previous.executeAfterConsistency(consistent);
              if (clock() >= cutAt) {
                // a time-out of 0 stops the run only once the wall clock has moved on by a
                // millisecond; -1 stops it at the next node
                label.setTimeOutMilliseconds(-1);
              }
              return c;
            }

            @Override
            public void setChildrenListeners(ConsistencyListener[] children) {
              // no children
            }

            @Override
            public void setChildrenListeners(ConsistencyListener child) {
              // no children
            }
          });
    }

    /**
     * Ends a run of branch and bound.
     *
     * @return true if it was cut for the dives or used up their node budget, so the search goes on
     */
    boolean endRun() {
      runCalls = store.numberConsistencyCalls - calls;
      runNanos = clock() - runStart;
      if (cut) {
        if (CdclSolver.VIRTUAL_CLOCK) {
          label.setConsistencyListener(beforeCut);
        }
        setSearchTimeout(label);
        diving = resume();
        return diving;
      }
      if (run) {
        label.setNodesOut(Long.MAX_VALUE);
        if (resume()) {
          nodes *= 2;
          return true;
        }
      }
      return false;
    }

    // a run stopped by its limit before the time-out goes on
    private boolean resume() {
      if (label.timeOutOccured && options.timeLeft()) {
        label.timeOutOccured = false;
        return true;
      }
      return false;
    }

    /**
     * Dives under a bound on the cost until one finds a better solution, the dives have spent the
     * calls of consistency or the time, or the bound fails at the root.
     *
     * @param limit the bound on the cost
     * @param budget the calls of consistency the dives may spend
     * @param nanos the time the dives may spend, in nanoseconds
     * @return true when a dive found a better solution
     */
    private boolean probe(double limit, long budget, long nanos) {
      if (floatDive == null) {
        floatDive =
            new FloatDive(
                store,
                ((SplitSelectFloat<?>) select).searchVariables,
                cost,
                options.getRandomSeed());
      }
      double before = label.getCostValueFloat();
      long end = store.numberConsistencyCalls + budget;
      long endTime = clock() + nanos;
      boolean better = false;
      boolean more = true;
      while (more) {
        if (options.getRemainingTimeOut() == 1) {
          label.timeOutOccured = true;
        } else {
          better = dive(limit) && label.getCostValueFloat() < before;
        }
        if (better) {
          floatDive.improved();
        } else {
          floatDive.failed();
        }
        more =
            !better
                && !rootFailed
                && !label.timeOutOccured
                && store.numberConsistencyCalls < end
                && clock() - endTime < 0;
      }
      return better;
    }

    /**
     * Makes one dive and, when it narrows every float search variable, hands the box to the search,
     * which labels what is left (integer variables) within a few nodes and records the solution.
     *
     * @return true if the search found a solution
     */
    private boolean dive(double limit) {
      boolean found = false;
      assert propagated() : "dive opens a level with propagation queued";
      store.setLevel(base + 1);
      // a bound that fails at the root fails every dive
      rootFailed = true;
      try {
        if (limit != Double.MAX_VALUE) {
          cost.domain.inMax(store.level, cost, limit);
        }
        rootFailed = !diveConsistency();
        floatDive.setDeadline(timeOutDeadline());
        if (!rootFailed && floatDive.dive()) {
          if (listener != null) {
            listener.setSolutionLimit(listener.solutionsNo() + 1);
          }
          label.setNodesOut((long) label.getNodes() + POINT_PROBE_NODES);
          found = label.labeling(store, select, cost);
        }
      } catch (FailException _) {
        store.clearChanged();
      } finally {
        while (store.level > base) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
        if (listener != null) {
          listener.setSolutionLimit(solutionLimit);
        }
        label.setNodesOut(Long.MAX_VALUE);
        // the node limit stops the search as a time-out does
        resume();
      }
      return found;
    }
  }

  // the finest precision of the float searches made; a sequence of float searches of different
  // precisions proves the optimum to the finest (as free search does, keepAnnotationPrecision):
  // after a run the precision in force is the one of the outermost float search, and
  // seq_search([float_search 0.05, float_search 1e-6]) ended 4 % above the optimum
  private double floatSearchPrecision = Double.POSITIVE_INFINITY;

  // the precision of the optimum: relative to its magnitude, as the gaps of Ibex and SCIP
  // the precision is read at each use: the search sets the precision of its annotation when it
  // starts
  private double gap(double best) {
    return Math.min(FloatDomain.precision(), floatSearchPrecision) * Math.max(1, Math.abs(best));
  }

  private static final boolean FLOAT_BISECT_START =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.floatBisectStart", "true"));

  private static final boolean FLOAT_RESTART =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.floatRestart", "true"));

  // the nodes of a point probe
  private static final int POINT_PROBE_NODES = 1000;

  private long pointProbes;

  private long pointProbeSolutions;

  /**
   * The bound for the next solution of a float cost minimised by bisection: the middle of [lo,
   * best], or best minus the precision once that range is narrower than four times the precision.
   * Far above lo (by more than {@link #FAR} times max(1, |best|), as for a cost with no finite
   * bound), the bound is best minus max(1, |best|): a search that ends under it gives a lo to
   * bisect from.
   */
  private static boolean far(double lo, double best, boolean off) {
    return !off && best - lo > FAR * Math.max(1, Math.abs(best));
  }

  static double floatCostBound(double lo, double best, double eps) {
    double exact = best - eps;
    if (best - lo <= 4 * eps) {
      return exact;
    }
    double scale = Math.max(1, Math.abs(best));
    if (best - lo > FAR * scale) {
      return Math.min(exact, best - scale);
    }
    return Math.min(exact, lo / 2 + best / 2);
  }

  /**
   * Sets up cost variable for optimization (minimize or maximize).
   *
   * @param kind the solve kind AST node
   * @param solveKind the solve kind (1 for minimize, 2 for maximize)
   * @return the cost variable to use for optimization
   */
  private Var setupCostVariable(SimpleNode kind, int solveKind) {
    Var cost = getCost((ASTSolveExpr) kind.jjtGetChild(0));
    Var max_cost = null;
    objectiveVariable = cost;

    if (cost != null) {
      if (solveKind == 1) { // minimize
        costVariable = cost;
        return cost;
      } else { // maximize
        max_cost =
            new IntVar(store, "-" + cost.id(), -((IntVar) cost).max(), -((IntVar) cost).min());
        pose(new XplusYeqC((IntVar) max_cost, (IntVar) cost, 0));
        costVariable = max_cost;
        return max_cost;
      }
    } else {
      cost = getCostFloat((ASTSolveExpr) kind.jjtGetChild(0));
      if (solveKind == 1) { // minimize
        costVariable = cost;
        return cost;
      } else { // maximize
        max_cost =
            new FloatVar(
                store, "-" + cost.id(), -((FloatVar) cost).max(), -((FloatVar) cost).min());
        pose(new PplusQeqR((FloatVar) max_cost, (FloatVar) cost, new FloatVar(store, 0.0, 0.0)));
        costVariable = max_cost;
        return max_cost;
      }
    }
  }

  /**
   * Prints the result status based on search outcome.
   *
   * @param interrupted whether the search was interrupted
   * @param result whether a solution was found
   * @param timeoutOccurred whether a timeout occurred
   * @param isComplete whether the search exploration is complete
   */
  void printResultStatus(
      boolean interrupted, boolean result, boolean timeoutOccurred, boolean isComplete) {
    // a box the float completion gave up may hold a solution, or a better one
    isComplete &= !floatCheckGaveUp;
    if (result || (rs != null && rs.atLeastOneSolution() && !interrupted)) {
      printResultStatusWhenSolutionFound(interrupted, timeoutOccurred, isComplete);
      return;
    }
    if (timeoutOccurred) {
      IO.println("=====UNKNOWN=====");
      IO.println(TIME_OUT_MSG);
      return;
    }
    if (interrupted) {
      IO.println("%% =====INTERRUPTED=====");
      return;
    }
    if (isComplete && relaxedSearchComplete() && !clampedDomainsHideSolutions()) {
      IO.println("=====UNSATISFIABLE=====");
      writeUnsatToOutputFile();
      return;
    }
    IO.println("=====UNKNOWN=====");
  }

  private void printResultStatusWhenSolutionFound(
      boolean interrupted, boolean timeoutOccurred, boolean isComplete) {
    if (!optimization && options.getAll()) {
      printAllSolutionsResult(interrupted, timeoutOccurred, isComplete);
      return;
    }
    if (optimization) {
      printOptimizationResult(interrupted, timeoutOccurred, isComplete);
    }
  }

  private void printAllSolutionsResult(
      boolean interrupted, boolean timeoutOccurred, boolean isComplete) {
    if (interrupted) {
      return;
    }
    if (isComplete
        && !timeoutOccurred
        && isSearchComplete()
        && relaxedSearchComplete()
        && !clampedDomainsCutSolutions()) {
      IO.println(SEPARATOR_LINE);
    } else if (timeoutOccurred) {
      IO.println(TIME_OUT_MSG);
    }
  }

  private void printOptimizationResult(
      boolean interrupted, boolean timeoutOccurred, boolean isComplete) {
    if (gapReached() && !interrupted) {
      // stopped by --gap: the best solution is optimal only when the bound reached it
      if (objectiveGap.proved()
          && !floatCheckGaveUp
          && relaxedSearchComplete()
          && clampedDomainsKeepOptimum()) {
        IO.println(SEPARATOR_LINE);
      }
      return;
    }
    if (!interrupted
        && isComplete
        && !timeoutOccurred
        && isSearchComplete()
        && relaxedSearchComplete()
        && clampedDomainsKeepOptimum()) {
      if (objectiveGap != null) {
        // the search proved the best solution optimal
        objectiveGap.optimal();
      }
      IO.println(SEPARATOR_LINE);
    } else if (timeoutOccurred) {
      IO.println(TIME_OUT_MSG);
    }
  }

  /**
   * Relax and reconstruct and on_restart are complete only when their restart search explored
   * everything.
   */
  private boolean relaxedSearchComplete() {
    return relaxVars == null && dictionary.onRestart == null || rs == null || rs.complete();
  }

  /**
   * A declared domain narrowed to JaCoP's integer range cuts values off the search; the optimum
   * found is still the optimum of the model when only the objective was cut, on its worse side.
   */
  private boolean clampedDomainsKeepOptimum() {
    if (floatAtRangeEnd && !relaxationProvesBest()
        || expUnderflowAtBest
        || dictionary.floatDomainsNarrowed()
        || dictionary.constantBeyondRange()) {
      return false;
    }
    if (!dictionary.domainsClamped()
        || dictionary.onlyObjectiveWorseSideClamped(objectiveVariable, minimize)) {
      return true;
    }
    if (dictionary.clampsCutNoSolution()) {
      // the rows keep every narrowed variable within the range: no solution was cut off
      return true;
    }
    if (!(objectiveVariable instanceof IntVar objective)) {
      return false;
    }
    // the solutions better than the best one must not lie beyond the narrowed domains
    int best = bestPrintedCost.get();
    if (best == Integer.MAX_VALUE && options.portfolioWorker() != null) {
      // a portfolio thread may end its search, or prove a bound, without a solution of its own
      // under the best one of the portfolio: the bound is the narrowed model's, so the objective
      // must keep its value. Shown harmless for satisfiability alone, a cut value of the objective
      // may be moved: x >= -1 for x in {-600000000, -1, 4} proved x = -1 optimal
      if (clampBoundHarmless == null) {
        clampBoundHarmless =
            dictionary.clampsHarmless(objective, -ClampedBounds.INF, ClampedBounds.INF);
      }
      return clampBoundHarmless;
    }
    if (best == Integer.MAX_VALUE) {
      return dictionary.clampsHarmless(null, -ClampedBounds.INF, ClampedBounds.INF);
    }
    if (best != clampCheckedCost) {
      clampCheckedCost = best;
      // the cost is the objective when minimising and its negation when maximising
      clampHarmless =
          minimize
              ? dictionary.clampsHarmless(objective, -ClampedBounds.INF, (long) best - 1)
              : dictionary.clampsHarmless(objective, -(long) best + 1, ClampedBounds.INF);
    }
    return clampHarmless;
  }

  // whether the best solution printed has an exp argument where exp underflows, whose result is
  // read back (Tables.expUnderflowInSolution), and whether that was warned about
  private volatile boolean expUnderflowAtBest;
  private boolean expUnderflowWarned;

  // whether the best solution printed has a float variable declared without bounds at the end of
  // the float range, and its cost (minimised)
  private volatile boolean floatAtRangeEnd;

  private volatile double floatAtRangeEndCost;

  /**
   * Tells whether the float relaxation proves the best solution optimal for the model whose var
   * floats declared without bounds are free beyond JaCoP's float range. At the root, the relaxation
   * solves the rows over the domains with every end beyond 1e12 taken as infinite and checks its
   * optimal point in exact arithmetic (LinearFloatRelaxation.rootBound and rootCost); when the rows
   * are the whole model, its optimum lies between that bound and the cost of that point, whatever
   * values the variables at the end of the range take. The best cost must lie within a tolerance of
   * both: of the bound, or a better solution may exist, and of the cost of the point, or the best
   * solution, which holds only by cancellation at the end of the range, costs less than the optimum
   * (obj = -1e9 printed for the optimum -1e10 / 70). A bound alone would not do: on an infeasible
   * model every bound holds. The tolerance does not follow a coarse float_search precision, whose
   * gap 10 * 1e150 admitted any cost.
   */
  private boolean relaxationProvesBest() {
    if (floatRelaxation == null || !floatRelaxation.isLinearModel()) {
      return false;
    }
    double best = floatAtRangeEndCost;
    double tolerance = Math.min(gap(best), RELAXATION_TOLERANCE * Math.max(1, Math.abs(best)));
    return floatRelaxation.rootBound() >= best - tolerance
        && floatRelaxation.rootCost() <= best + tolerance;
  }

  // the relative tolerance within which relaxationProvesBest takes the best cost as the optimum
  private static final double RELAXATION_TOLERANCE = 1e-6;

  // The magnitude beyond which a var float declared without bounds counts as at the end of JaCoP's
  // float range (1e150): its square root. The search reaches such values only from the end: the
  // default split halves from +-1e150 and needs 250 halvings to come below 1e75, and the gap stop
  // of a float_search precision p ends within a factor 1 + p of the end (precision 0.1 stopped at
  // 9.98e149, beyond any fixed relative distance from it). Rows through such a value hold only
  // within its rounding error, an ulp of 1e59 times their weights, so a solution there may hold
  // only by cancellation (x0 = -7.5e149, x1 = 7.5e149 printed obj = -1e9 for the optimum -1.43e8,
  // and an LP infeasible by 1e-8 printed a solution), and a product of two such values leaves the
  // range. A bound declared by the model is its own and never counts.
  private static final double RANGE_END = Math.sqrt(VariablesParameters.MAX_FLOAT);

  /**
   * Tells whether, in the current solution, the objective or a constrained float variable declared
   * without bounds (var float) lies beyond RANGE_END, the square root of JaCoP's float range, in
   * magnitude. The end of the range is no bound of the model, so the better solutions beyond it are
   * not refuted, and a solution near it may hold only within rounding errors. A bound declared at
   * the end of the range (var -1.0e150..2.5) is the model's own and does not count.
   */
  private boolean unboundedFloatAtRangeEnd() {
    for (FloatVar v : dictionary.unboundedFloatVariables()) {
      if (v != null
          && (v.min() < -RANGE_END || v.max() > RANGE_END)
          && (v == objectiveVariable || v == costVariable || v.sizeConstraintsOriginal() > 0)) {
        return true;
      }
    }
    return false;
  }

  // the best cost for which clampHarmless was computed
  private int clampCheckedCost = Integer.MAX_VALUE;
  private boolean clampHarmless;
  // whether the narrowing keeps the objective of every solution, for a portfolio thread
  private Boolean clampBoundHarmless;

  /** Whether the narrowing of declared domains may hide a solution of a satisfaction problem. */
  private boolean clampedDomainsHideSolutions() {
    return dictionary.floatDomainsNarrowed()
        // a var float declared without bounds is created over JaCoP's float range, which may
        // cut off every solution (float_le(1.0e200, f)), unless the rows of the float relaxation
        // alone have none
        || dictionary.floatWithoutBounds()
            && !(floatRelaxation != null
                && floatRowsOfModel
                && floatRelaxation.rootInfeasibleWithoutRange())
        || dictionary.constantBeyondRange()
        || dictionary.domainsClamped()
            && (!dictionary.clampsHarmless(null, -ClampedBounds.INF, ClampedBounds.INF)
                // a portfolio thread searches under the bound of the portfolio's best solution:
                // finding none proves that solution optimal, which needs the objective kept
                || options.portfolioWorker() != null
                    && objectiveVariable != null
                    && !clampedDomainsKeepOptimum());
  }

  // whether the narrowing of declared domains may cut off some of the solutions an enumeration
  // prints: a solution moved to the end of the range, as for clampedDomainsHideSolutions, is
  // another one
  private boolean clampedDomainsCutSolutions() {
    return dictionary.floatDomainsNarrowed()
        || dictionary.constantBeyondRange()
        || dictionary.domainsClamped() && !dictionary.clampsCutNoSolution();
  }

  private boolean isSearchComplete() {
    if (gapReached()) {
      // stopped by --gap: complete only when the bound reached the best solution
      return objectiveGap.proved();
    }
    return options.getNumberSolutions() == -1 || options.getNumberSolutions() > numberSolutions;
  }

  private void writeUnsatToOutputFile() {
    if (options.getOutputFilename().isEmpty()) {
      return;
    }
    try {
      Files.writeString(Path.of(options.getOutputFilename()), "=====UNSATISFIABLE=====");
    } catch (IOException e1) {
      log.error("Failed to write output to {}", options.getOutputFilename(), e1);
    }
  }

  /**
   * Prints statistics for single search execution.
   *
   * @param interrupted whether the search was interrupted
   * @param result whether a solution was found
   */
  void printStatisticsForSingleSearch(boolean interrupted, boolean result) {
    if (floatRelaxation != null && options.searchStatistics()) {
      long[] c = floatRelaxation.counts();
      IO.println("%%%mzn-stat: floatLpRows=" + floatRelaxation.rows());
      IO.println("%%%mzn-stat: floatLpSolves=" + c[0]);
      IO.println("%%%mzn-stat: floatLpBounds=" + c[1]);
      IO.println("%%%mzn-stat: floatLpFailures=" + c[2]);
      IO.println("%%%mzn-stat: floatLpPointProbes=" + pointProbes);
      IO.println("%%%mzn-stat: floatLpPointSolutions=" + pointProbeSolutions);
    }
    if (floatDive != null && options.searchStatistics()) {
      IO.println(
          "%%%mzn-stat: floatDives="
              + floatDive.dives()
              + "\n%%%mzn-stat: floatDiveSteps="
              + floatDive.steps()
              + "\n%%%mzn-stat: floatDiveSolutions="
              + floatDive.improvements());
    }

    printLinearRelaxationStatistics();
    printCostNetworkStatistics();
    printFixedFirstStatistics();

    if (label == null) {
      IO.println("%% =====INTERRUPTED=====\n%% Model not yet posed..");
      return;
    }

    if (lcg != null || pureSat != null) {
      printLcgStatistics(interrupted);
      return;
    }

    if (freeSearch != null) {
      // under -f the annotation's search after free search first (fixedSearchFirst) may have
      // decided the model that free search left at its time limit
      boolean decided = fixedFirstOutcome == 1;
      boolean complete =
          decided
              || freeSearchStatus == FreeSearch.Status.OPTIMAL
              || freeSearchStatus == FreeSearch.Status.UNSATISFIABLE;
      // a solution of local search or of LCG counts: free search then only looked for a better one
      printResultStatus(
          interrupted,
          freeSearch.getSolutions() > 0
              || localSearch != null && localSearch.getSolutions() > 0
              || (slowLcg != null || decided) && numberSolutions > 0,
          freeSearch.limitReached() && !decided,
          complete && !interrupted);
      if (options.getStatistics()) {
        // the solutions printed, as for the other searches: LCG or local search before free search
        // printed solutions that free search did not find (an enumeration LCG handed over)
        printStatisticsOutput(numberSolutions);
        if (slowLcg != null && options.searchStatistics()) {
          // the conflicts of LCG free search before it gave way
          IO.println("%%%mzn-stat: lcgSlowConflicts=" + slowLcg.sat().conflicts);
          IO.println("%%%mzn-stat: lcgSlowDeferred=" + lcgSlowDeferred);
          IO.println("%%%mzn-stat: lcgSlowUnsolved=" + lcgSlowUnsolved);
          IO.println("%%%mzn-stat: lcgHopeless=" + lcgHopeless);
          IO.println("%%%mzn-stat: lcgWeak=" + lcgWeak);
          IO.println("%%%mzn-stat: lcgSlowCoreKeeps=" + lcgSlowCoreKeeps);
        }
      }
      return;
    }

    printResultStatus(
        interrupted,
        result,
        label.timeOutOccured,
        // a seq_search below a priority_search applies the LDS or credit of its own sub-searches
        COMPLETE.equals(si.exploration())
            && !heuristicSeqSearch
            && (rs == null || !rs.restartsLimitReached()));

    if (options.getStatistics()) {
      // the searches below the first one count the solutions of their own and of each other
      // (with a completion of hidden floats below that of hidden integers, 2 for one solution), so
      // count the solutions that were reported instead
      printStatisticsOutput(numberSolutions);
    }
  }

  private int[] gatherSingleSearchStats() {
    int nodes = 0;
    int wrong = 0;
    int depth = 0;
    int solutions = 0;

    if (!defaultSearch) {
      nodes = label.getNodes();
      wrong = label.getWrongDecisions();
      depth = label.getMaximumDepth();
      solutions = label.getSolutionListener().solutionsNo();
    }

    for (DepthFirstSearch<T> l : finalSearch) {
      if (l != null) {
        nodes += l.getNodes();
        wrong += l.getWrongDecisions();
        depth += l.getMaximumDepth();
        solutions = l instanceof PrioritySearch ? solutions : l.getSolutionListener().solutionsNo();
      }
    }

    return new int[] {nodes, wrong, depth, solutions};
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T>[] setSubSearchForAll(DepthFirstSearch<T> label, Options opt) {

    DepthFirstSearch<T>[] intAndSetSearch = new DepthFirstSearch[9];
    setUpDistinctOutputs(label);

    DefaultSearchVars searchVars = new DefaultSearchVars(dictionary);

    // With all solutions requested the default search also labels the output variables first:
    // labelling every variable would report a solution again for each assignment of variables
    // that are not output, such as the Boolean of a half-reification. This holds for the
    // complementary search (-cs) too, whose search over all variables would otherwise print the
    // same output solution once per assignment of the other variables.
    boolean outputVarsOnly = options.getAll() || (!options.complementarySearch() && label != null);
    if (outputVarsOnly) {
      searchVars.outputVars();
    }

    IntVar[] intSearchVariables = searchVars.getIntVars();
    SetVar[] setSearchVariables = searchVars.getSetVars();
    BooleanVar[] boolSearchVariables = searchVars.getBoolVars();
    FloatVar[] floatSearchVariables = searchVars.getFloatVars();

    if (outputVarsOnly
        && label != null
        && !options.freeSearch()
        && noSearchVariables(
            intSearchVariables, boolSearchVariables, setSearchVariables, floatSearchVariables)) {
      // every output variable is fixed already (root probing of presolve fixes them): labelling
      // every variable instead would report the one output solution again for each assignment of
      // the other variables, so they are only completed once
      intAndSetSearch[4] = addCompletionSearch(label, Set.of());
      if (intAndSetSearch[4] != null) {
        return intAndSetSearch;
      }
    }

    if (shouldUseDefaultSearchVars(
        intSearchVariables, boolSearchVariables, setSearchVariables, floatSearchVariables)) {
      // no output to label and no annotation: the search of every variable decides the variables
      // that are not printed too
      boolean noOutputToLabel =
          outputVarsOnly
              && label == null
              && noSearchVariables(
                  intSearchVariables,
                  boolSearchVariables,
                  setSearchVariables,
                  floatSearchVariables);
      outputVarsOnly = false;
      searchVars.defaultVars();
      intSearchVariables = searchVars.getIntVars();
      setSearchVariables = searchVars.getSetVars();
      boolSearchVariables = searchVars.getBoolVars();
      floatSearchVariables = searchVars.getFloatVars();
      if (noOutputToLabel) {
        setUpDistinctOutputs(
            Stream.of(
                    intSearchVariables,
                    boolSearchVariables,
                    setSearchVariables,
                    floatSearchVariables)
                .flatMap(Arrays::stream)
                .toList());
      }
    }

    if (opt.debug()) {
      IO.println(searchVars);
    }

    boolean noOutputSearch =
        noSearchVariables(
            intSearchVariables, boolSearchVariables, setSearchVariables, floatSearchVariables);
    // The output variables that no constraint touches are labelled below the completion search:
    // above it, every failure of the completion re-enumerated their values (the bisection of an
    // untouched float down to its precision for each failure).
    // The search over all variables labels those that no constraint touches after the others too:
    // a restart search without annotation searched a failing tree again for each value of a free
    // variable of a large domain, and its limit never reached the end.
    Set<Var> untouched =
        untouchedOutputs(
            intSearchVariables,
            boolSearchVariables,
            setSearchVariables,
            floatSearchVariables,
            !outputVarsOnly);
    // Without annotation and with all unfixed output variables untouched, the first search would
    // be the completion, which no caller expects: an integer search with no variable stands above
    // it instead, so the completion is still decided before the untouched variables.
    boolean emptyFirst = false;
    if (label == null
        && untouched.size()
            == intSearchVariables.length
                + boolSearchVariables.length
                + setSearchVariables.length
                + floatSearchVariables.length) {
      if (outputVarsOnly) {
        emptyFirst = true;
      } else {
        untouched = Set.of();
      }
    }
    if (!untouched.isEmpty()) {
      Set<Var> free = untouched;
      intSearchVariables =
          Arrays.stream(intSearchVariables).filter(v -> !free.contains(v)).toArray(IntVar[]::new);
      boolSearchVariables =
          Arrays.stream(boolSearchVariables)
              .filter(v -> !free.contains(v))
              .toArray(BooleanVar[]::new);
      setSearchVariables =
          Arrays.stream(setSearchVariables).filter(v -> !free.contains(v)).toArray(SetVar[]::new);
      floatSearchVariables =
          Arrays.stream(floatSearchVariables)
              .filter(v -> !free.contains(v))
              .toArray(FloatVar[]::new);
    }

    DepthFirstSearch<T> lastSearch = label;
    DepthFirstSearch<T> intSearch = new DepthFirstSearch<>();

    if (opt.debug()) {
      intSearch.setConsistencyListener(failStatistics);
    }

    if (setSearchVariables.length != 0) {
      // add set search containing all variables to be sure that they get a value
      DepthFirstSearch<T> setSearch = new DepthFirstSearch<>();

      if (opt.debug()) {
        setSearch.setConsistencyListener(failStatistics);
      }

      SelectChoicePoint<SetVar> setSelect =
          options.freeSearch() || options.complementarySearch()
              ? new SimpleSelect<>(
                  setSearchVariables, new AfcMaxDeg<>(store), new IndomainSetMin<>())
              : new SimpleSelect<>(setSearchVariables, null, new IndomainSetMin<>());

      if (variableSelection == null) {
        variableSelection = (SelectChoicePoint<T>) setSelect;
      }
      setSearch.setSelectChoicePoint((SelectChoicePoint<T>) setSelect);
      setSearch.setPrintInfo(false);
      if (lastSearch != null) {
        lastSearch.addChildSearch(setSearch);
      }
      lastSearch = setSearch;
      if (intSearchVariables.length == 0
          && boolSearchVariables.length == 0
          && floatSearchVariables.length == 0) {
        setSearch.setSolutionListener(new CostListener<>());
      }

      if (costVariable != null) {
        intSearch.setCostVar(costVariable);
        intSearch.setOptimize(true);
      }

      setSearchTimeout(setSearch);

      intAndSetSearch[0] = setSearch;
    }

    if (intSearchVariables.length != 0 || emptyFirst) {
      // add search containing int variables to be sure that they get a value
      SelectChoicePoint<IntVar> intSelect;
      if (options.freeSearch() || options.complementarySearch()) {
        intSelect =
            new SimpleSelect<>(intSearchVariables, new AfcMaxDeg<>(store), new IndomainMin<>());
      } else {
        // x <= middle keeps the order of the solutions of x = min, but needs only a
        // logarithmic number of nested choices to reach a value of a large domain
        SplitSelect<IntVar> split =
            new SplitSelect<>(intSearchVariables, null, new IndomainMiddle<>());
        // After the search of the annotation, last conflict backtracks straight to the decision
        // of the annotation that left no value for a variable, as Choco's complementary search
        // does. A model without annotation keeps the plain split search.
        intSelect = label != null ? new LastConflictSelect<>(split, new IndomainMiddle<>()) : split;
      }

      if (variableSelection == null) {
        variableSelection = (SelectChoicePoint<T>) intSelect;
      }
      intSearch.setSelectChoicePoint((SelectChoicePoint<T>) intSelect);
      intSearch.setPrintInfo(false);
      if (lastSearch != null) {
        lastSearch.addChildSearch(intSearch);
      }
      lastSearch = intSearch;
      if (boolSearchVariables.length == 0 && floatSearchVariables.length == 0) {
        intSearch.setSolutionListener(new CostListener<>());

        if (costVariable != null) {
          intSearch.setCostVar(costVariable);
          intSearch.setOptimize(true);
        }
      }

      setSearchTimeout(intSearch);

      intAndSetSearch[1] = intSearch;
    }

    DepthFirstSearch<T> boolSearch = new DepthFirstSearch<>();

    if (opt.debug()) {
      boolSearch.setConsistencyListener(failStatistics);
    }

    if (boolSearchVariables.length != 0) {
      // add search containing boolean variables to be sure that they get a value
      SelectChoicePoint<BooleanVar> boolSelect =
          options.freeSearch() || options.complementarySearch()
              ? new SimpleSelect<>(boolSearchVariables, new AfcMax<>(store), new IndomainMin<>())
              : new SimpleSelect<>(boolSearchVariables, null, new IndomainMin<>());

      if (variableSelection == null) {
        variableSelection = (SelectChoicePoint<T>) boolSelect;
      }
      boolSearch.setSelectChoicePoint((SelectChoicePoint<T>) boolSelect);
      boolSearch.setPrintInfo(false);
      if (lastSearch != null) {
        lastSearch.addChildSearch(boolSearch);
      }
      lastSearch = boolSearch;
      if (floatSearchVariables.length == 0) {
        boolSearch.setSolutionListener(new CostListener<>());

        if (costVariable != null) {
          intSearch.setCostVar(costVariable);
          intSearch.setOptimize(true);
        }
      }

      // time-out option
      int to = options.getRemainingTimeOut();
      if (to > 0) {
        boolSearch.setTimeOutMilliseconds(to);
      }

      intAndSetSearch[2] = boolSearch;
    }

    if (floatSearchVariables.length != 0) {
      // add float search containing all variables to be sure that they get a value
      DepthFirstSearch<T> floatSearch = new DepthFirstSearch<>();

      if (opt.debug()) {
        floatSearch.setConsistencyListener(failStatistics);
      }

      SelectChoicePoint<Var> floatSelect =
          options.freeSearch() || options.complementarySearch()
              ? new SplitSelectFloat<>(store, floatSearchVariables, freeFloatChoice())
              : new SplitSelectFloat<>(store, floatSearchVariables, null);

      if (variableSelection == null) {
        variableSelection = (SelectChoicePoint<T>) floatSelect;
      }
      floatSearch.setSelectChoicePoint((SelectChoicePoint<T>) floatSelect);
      attachFloatCid(floatSearch, floatSearchVariables);
      floatSearch.setPrintInfo(false);
      if (lastSearch != null) {
        lastSearch.addChildSearch(floatSearch);
      }
      floatSearch.setSolutionListener(new CostListener<>());

      if (costVariable != null) {
        intSearch.setCostVar(costVariable);
        intSearch.setOptimize(true);
      }

      setSearchTimeout(floatSearch);

      lastSearch = floatSearch;
      intAndSetSearch[3] = floatSearch;
    }

    if (outputVarsOnly && (lastSearch != label || !untouched.isEmpty())) {
      intAndSetSearch[4] = addCompletionSearch(lastSearch, untouched);
    }

    if (!untouched.isEmpty()) {
      DepthFirstSearch<T> parent =
          intAndSetSearch[4] == null
              ? lastSearch
              : floatCompletion != null
                  ? floatCompletion
                  : completionChild != null ? completionChild : completionSearch;
      addUntouchedSearches(parent, intAndSetSearch[4] != null, untouched, intAndSetSearch);
    }

    if (distinctOutputs != null) {
      Set<Var> last = Collections.newSetFromMap(new IdentityHashMap<>());
      last.addAll(untouched);
      // an untouched output that the annotation decides is not labelled last
      if (si != null) {
        removeAnnotated(si, last);
      }
      untouchedLast = last;
    }

    if (noOutputSearch) {
      handleTrivialSolution();
    }

    return intAndSetSearch;
  }

  /**
   * Under -a and -n N of a satisfaction model, sets up {@link #distinctOutputs} when the search
   * annotation decides a variable that is not printed and not fixed: other values of it can
   * complete the same output, which the search would then print again. A model whose annotation
   * decides printed variables only keeps nothing.
   *
   * @param label the search of the annotation, or null without annotation
   */
  private void setUpDistinctOutputs(DepthFirstSearch<T> label) {
    distinctOutputs = null;
    untouchedLast = Set.of();
    if (label == null || si == null || costVariable != null || !options.getAll()) {
      return;
    }
    List<Var> printed = printedVariables();
    Map<Var, Boolean> determined = new IdentityHashMap<>();
    for (Var v : searchedPrinted(printed)) {
      determined.put(v, true);
    }
    if (!decidesHidden(si, determined)) {
      return;
    }
    distinctOutputs = new DistinctOutputs<>(printed.toArray(new Var[0]));
  }

  /**
   * Under -a and -n N of a satisfaction model without annotation, sets up {@link #distinctOutputs}
   * when the given variables, which the search labels instead of the outputs, hold one whose value
   * the output does not fix.
   *
   * @param searched the variables of the search
   */
  private void setUpDistinctOutputs(List<Var> searched) {
    if (distinctOutputs != null || costVariable != null || !options.getAll()) {
      return;
    }
    List<Var> printed = printedVariables();
    Map<Var, Boolean> determined = new IdentityHashMap<>();
    for (Var v : searchedPrinted(printed)) {
      determined.put(v, true);
    }
    for (Var v : searched) {
      if (!determined(v, determined)) {
        distinctOutputs = new DistinctOutputs<>(printed.toArray(new Var[0]));
        return;
      }
    }
  }

  // the variables of the searched store that hold the printed values (with presolve the copies)
  private Set<Var> searchedPrinted(List<Var> printed) {
    Set<Var> searched = Collections.newSetFromMap(new IdentityHashMap<>());
    for (Var v : printed) {
      // and the variable that a printed variable is an alias of (bool2int, int_eq), which the
      // annotation names in its place: it has the printed value
      Var alias = v instanceof IntVar x ? output.getAlias(x) : v;
      for (Var w : alias == v ? List.of(v) : List.of(v, alias)) {
        Var copy = presolve == null ? w : presolve.get(w);
        if (copy != null) {
          searched.add(copy);
        }
      }
    }
    return searched;
  }

  /**
   * Whether the annotation names a variable whose value the output does not fix: a variable that is
   * not fixed, not printed and not defined (defines_var) by variables that the output fixes.
   *
   * @param item the annotation
   * @param determined whether the output fixes a variable, for the variables decided so far
   * @return true if some variable of the annotation can take several values with one output
   */
  private boolean decidesHidden(SearchItem<?> item, Map<Var, Boolean> determined) {
    if (item.vars() != null) {
      for (Var v : item.vars()) {
        if (v != null && !determined(v, determined)) {
          return true;
        }
      }
    }
    if (item.getSearchItems() != null) {
      for (SearchItem<?> sub : item.getSearchItems()) {
        if (decidesHidden(sub, determined)) {
          return true;
        }
      }
    }
    return false;
  }

  // whether the output fixes the value of v: v is fixed, printed, or defined by such variables
  private boolean determined(Var v, Map<Var, Boolean> determined) {
    if (v.singleton()) {
      return true;
    }
    Boolean known = determined.get(v);
    if (known != null) {
      return known;
    }
    if (v instanceof IntVar x && dictionary.getAlias(x) != x) {
      boolean aliased = determined(dictionary.getAlias(x), determined);
      determined.put(v, aliased);
      return aliased;
    }
    // presolve copies a variable it eliminated as a stand-in, which a definition would take for
    // fixed, and an output that the store does not hold is not what the definition reads
    boolean definitions =
        dictionary.definitions != null
            && presolve == null
            && output.tableElimination == null
            && output.zeroSums == null
            && output.indexDisjunctions == null;
    Var[] by = definitions ? dictionary.definitions.get(v) : null;
    // a cycle of definitions fixes nothing
    determined.put(v, false);
    if (by == null) {
      return false;
    }
    for (Var w : by) {
      if (!determined(w, determined)) {
        return false;
      }
    }
    determined.put(v, true);
    return true;
  }

  private static void removeAnnotated(SearchItem<?> item, Set<Var> vars) {
    if (item.vars() != null) {
      for (Var v : item.vars()) {
        vars.remove(v);
      }
    }
    if (item.getSearchItems() != null) {
      for (SearchItem<?> sub : item.getSearchItems()) {
        removeAnnotated(sub, vars);
      }
    }
  }

  /**
   * Lets {@link #distinctOutputs} follow the decisions of the depth-first search of the annotation
   * and of the outputs, down to the completion search, so that it skips the branches whose leaves
   * all print an output printed already and keeps keys only below a decision that can repeat one.
   * Otherwise, with presolve (which searches copies), outputs whose values the store does not hold,
   * a priority search or a search with listeners of its own on its branches, every key is kept.
   */
  @SuppressWarnings("unchecked")
  private void trackDistinctOutputs(DepthFirstSearch<T> label) {
    if (distinctOutputs == null
        || distinctOutputs.tracking()
        || presolve != null
        || output.tableElimination != null
        || output.zeroSums != null
        || output.indexDisjunctions != null) {
      return;
    }
    List<DepthFirstSearch<T>> chain = new ArrayList<>();
    for (DepthFirstSearch<T> s = label;
        s != null && s != completionSearch && s != completionChild && s != floatCompletion;
        s =
            s.childSearches != null && s.childSearches[0] instanceof DepthFirstSearch<?> child
                ? (DepthFirstSearch<T>) child
                : null) {
      if (s instanceof PrioritySearch
          || s.getExitChildListener() != null
          || s.getDecisionListener() != null
          || s.childSearches != null && s.childSearches.length > 1) {
        return;
      }
      chain.add(s);
    }
    distinctOutputs.track(printedVariables(), untouchedLast);
    for (DepthFirstSearch<T> s : chain) {
      s.setDecisionListener(distinctOutputs);
    }
  }

  /**
   * Returns the given output variables that the search labels last, below the completion search.
   * The rule: a variable is labelled last when it is not fixed and not the objective, no constraint
   * of the loaded model touched it before presolve and no clause kept for the SAT or LCG solver
   * names it; when before presolve some variable of the default search that is not output (with
   * allVariables, where the given variables are all the variables of the search: any variable of
   * the default search) was touched and not fixed, so that the completion can fail; and when the
   * untouched variables together have more than {@link #FEW_ASSIGNMENTS} assignments (a float
   * counts as unbounded, a set as 2 to its undecided elements), so that re-enumerating them for
   * each failure below them is what hurts. Otherwise every variable stays where the outputs put it,
   * as it always did. The rule reads the model before presolve, so presolve, which removes
   * constraints, and the linear relaxation imposed after it, which spans what is left, do not
   * change the order of the search; the constraints imposed after presolve are implied by the model
   * or keep an optimum, so an untouched variable still takes any value, and -a prints each output
   * assignment once. A view and the base of a view come from an equation of the model, which
   * touched both.
   */
  private Set<Var> untouchedOutputs(
      IntVar[] ints, BooleanVar[] bools, SetVar[] sets, FloatVar[] floats, boolean allVariables) {
    if (!(allVariables ? touchedBeforePresolve : touchedHiddenBeforePresolve)) {
      return Set.of();
    }
    Set<Var> clauseVars = clauseVariables();
    Set<Var> untouched = new LinkedHashSet<>();
    for (Var[] vars : List.<Var[]>of(ints, bools, sets, floats)) {
      for (Var v : vars) {
        if (!v.singleton()
            && v != costVariable
            && untouchedBeforePresolve.contains(v)
            && !clauseVars.contains(v)) {
          untouched.add(v);
        }
      }
    }
    return fewAssignments(untouched) ? Set.of() : untouched;
  }

  // the most assignments of the untouched variables that the search still labels where the model
  // puts them: re-enumerating them for each failure of what is below costs at most this factor
  private static final double FEW_ASSIGNMENTS = 1024;

  /**
   * Whether the variables have at most {@link #FEW_ASSIGNMENTS} assignments together: the product
   * of the sizes of the integer domains, of 2 to the number of undecided elements of each set, and
   * no bound for a float, whose bisection goes down to the precision.
   */
  private static boolean fewAssignments(Collection<Var> vars) {
    double assignments = 1;
    for (Var v : vars) {
      assignments *=
          switch (v) {
            case FloatVar f -> Double.POSITIVE_INFINITY;
            case SetVar set ->
                Math.pow(2, (double) set.dom().lub().getSize() - set.dom().glb().getSize());
            default -> v.getSize();
          };
    }
    return assignments <= FEW_ASSIGNMENTS;
  }

  /** The variables of the clauses kept for the SAT or LCG solver. */
  private Set<Var> clauseVariables() {
    Set<Var> clauseVars = new HashSet<>();
    for (IntVar[][] clause : sat.collectedClauses()) {
      clauseVars.addAll(Arrays.asList(clause[0]));
      clauseVars.addAll(Arrays.asList(clause[1]));
    }
    return clauseVars;
  }

  /**
   * Records, before presolve, the variables that no constraint and no kept clause touches, and
   * whether a variable of the default search, or one of them that is not output, is touched and not
   * fixed. With presolve on the searched store has lost constraints that the model has, and a
   * variable they touched would otherwise be labelled last with presolve and not without it.
   */
  private void recordUntouched() {
    Set<Var> clauseVars = clauseVariables();
    Set<Var> untouched = Collections.newSetFromMap(new IdentityHashMap<>());
    for (int i = 0; i < store.size(); i++) {
      Var v = store.vars[i];
      if (v != null
          && !v.singleton()
          && v.dom().sizeConstraints() == 0
          && !clauseVars.contains(v)) {
        untouched.add(v);
      }
    }
    untouchedBeforePresolve = untouched;
    DefaultSearchVars outputVars = new DefaultSearchVars(dictionary);
    outputVars.outputVars();
    Set<Var> outputs = Collections.newSetFromMap(new IdentityHashMap<>());
    for (Var[] vars :
        List.<Var[]>of(
            outputVars.getIntVars(),
            outputVars.getBoolVars(),
            outputVars.getSetVars(),
            outputVars.getFloatVars())) {
      Collections.addAll(outputs, vars);
    }
    // the variables of the default search, which the completion search labels
    List<Var> all = new ArrayList<>(dictionary.defaultSearchVariables);
    all.addAll(dictionary.defaultSearchSetVariables);
    all.addAll(dictionary.defaultSearchFloatVariables);
    for (List<Var[]> arrays :
        List.of(
            dictionary.defaultSearchArrays,
            dictionary.defaultSearchSetArrays,
            dictionary.defaultSearchFloatArrays)) {
      for (Var[] vars : arrays) {
        Collections.addAll(all, vars);
      }
    }
    touchedBeforePresolve = false;
    touchedHiddenBeforePresolve = false;
    for (Var v : all) {
      if (!v.singleton() && !untouched.contains(v)) {
        touchedBeforePresolve = true;
        touchedHiddenBeforePresolve |= !outputs.contains(v);
      }
    }
  }

  /**
   * Labels the untouched output variables below parent, which then reports no solution itself:
   * sets, integers, Booleans and floats in that order, each with the value order of the output
   * search, so the first solution is the same. The searches go to the slots of searches after that
   * of the completion.
   */
  @SuppressWarnings("unchecked")
  private void addUntouchedSearches(
      DepthFirstSearch<T> parent,
      boolean belowCompletion,
      Set<Var> untouched,
      DepthFirstSearch<T>[] searches) {
    List<SelectChoicePoint<T>> selects = new ArrayList<>();
    SetVar[] sets = untouched.stream().filter(SetVar.class::isInstance).toArray(SetVar[]::new);
    IntVar[] ints =
        untouched.stream()
            .filter(v -> v instanceof IntVar && !(v instanceof BooleanVar))
            .toArray(IntVar[]::new);
    BooleanVar[] bools =
        untouched.stream().filter(BooleanVar.class::isInstance).toArray(BooleanVar[]::new);
    FloatVar[] floats =
        untouched.stream().filter(FloatVar.class::isInstance).toArray(FloatVar[]::new);
    if (sets.length > 0) {
      selects.add((SelectChoicePoint<T>) new SimpleSelect<>(sets, null, new IndomainSetMin<>()));
    }
    if (ints.length > 0) {
      selects.add((SelectChoicePoint<T>) new SplitSelect<>(ints, null, new IndomainMiddle<>()));
    }
    if (bools.length > 0) {
      selects.add((SelectChoicePoint<T>) new SimpleSelect<>(bools, null, new IndomainMin<>()));
    }
    if (floats.length > 0) {
      selects.add((SelectChoicePoint<T>) new SplitSelectFloat<>(store, floats, null));
    }
    // after the slot of the completion search: the first search in the slots is the main one
    int slot = 5;
    boolean first = belowCompletion;
    for (SelectChoicePoint<T> select : selects) {
      DepthFirstSearch<T> search = first ? new ExtensionSearch() : new DepthFirstSearch<>();
      first = false;
      if (options.debug()) {
        search.setConsistencyListener(failStatistics);
      }
      search.setSelectChoicePoint(select);
      search.setPrintInfo(false);
      parent.setSolutionListener(new SimpleSolutionListener<>());
      search.setSolutionListener(new CostListener<>());
      parent.addChildSearch(search);
      setSearchTimeout(search);
      searches[slot++] = search;
      parent = search;
    }
  }

  /**
   * The mode of org.jacop.fz.splitComputedFloats; any value but false, leaf, true and solution is
   * reported and read as leaf.
   */
  private static String splitComputedFloatsMode() {
    String mode = Tables.splitComputedFloatsMode();
    if (mode == null) {
      FzConsole.printlnErr(
          "%% Warning: org.jacop.fz.splitComputedFloats="
              + System.getProperty("org.jacop.fz.splitComputedFloats")
              + " is not false, leaf or solution; leaf is used");
      return "leaf";
    }
    return mode;
  }

  /**
   * With org.jacop.fz.splitComputedFloats set to leaf or solution, the float variables that
   * MiniZinc introduced (var_is_introduced or is_defined_var), that are not printed, and that the
   * constraint of their defines_var annotation computes from other floats (the result of
   * float_times, a term of float_lin_eq), but not through themselves: a cycle of definitions
   * decides none of its floats. Their bounds are only as narrow as the precision times the
   * derivative of the definition (h = 2000 x - 617 stays 2 wide when x is 0.001 wide), so the
   * completion splits those still wider than the precision after the others ({@link
   * ThenSplitFloat}, leaf) or once the others are split (solution). Unset or false, the completion
   * leaves every introduced float to propagation and this set is not used.
   */
  private Set<Var> computedHiddenFloats() {
    Set<Var> computed = Collections.newSetFromMap(new IdentityHashMap<>());
    computed.addAll(dictionary.functionalFloatVariables());
    computed.retainAll(new HashSet<>(dictionary.introducedFloatVariables()));
    dictionary.outputVariables.forEach(computed::remove);
    for (OutputArrayAnnotation a : dictionary.outputArray) {
      for (Var v : a.getArray()) {
        computed.remove(v);
      }
    }
    computed.removeAll(onDefinitionCycles(computed));
    return computed;
  }

  // the variables of the set that depend on themselves through the definitions of the set's
  // variables: Tarjan's strongly connected components, iterative, over the arguments in the set
  private Set<Var> onDefinitionCycles(Set<Var> nodes) {
    Map<Var, Integer> index = new IdentityHashMap<>();
    Map<Var, Integer> low = new IdentityHashMap<>();
    Set<Var> onStack = Collections.newSetFromMap(new IdentityHashMap<>());
    ArrayDeque<Var> stack = new ArrayDeque<>();
    Set<Var> cyclic = Collections.newSetFromMap(new IdentityHashMap<>());
    int counter = 0;
    for (Var root : nodes) {
      if (index.containsKey(root)) {
        continue;
      }
      ArrayDeque<Object[]> work = new ArrayDeque<>();
      work.push(new Object[] {root, 0});
      index.put(root, counter);
      low.put(root, counter++);
      stack.push(root);
      onStack.add(root);
      while (!work.isEmpty()) {
        Object[] frame = work.peek();
        Var v = (Var) frame[0];
        int next = (Integer) frame[1];
        Var[] arguments = dictionary.functionalFloatArguments(v);
        if (arguments != null && next < arguments.length) {
          frame[1] = next + 1;
          Var w = arguments[next];
          if (w == v) {
            cyclic.add(v);
          } else if (nodes.contains(w)) {
            if (!index.containsKey(w)) {
              index.put(w, counter);
              low.put(w, counter++);
              stack.push(w);
              onStack.add(w);
              work.push(new Object[] {w, 0});
            } else if (onStack.contains(w)) {
              low.put(v, Math.min(low.get(v), index.get(w)));
            }
          }
          continue;
        }
        work.pop();
        if (!work.isEmpty()) {
          Var parent = (Var) work.peek()[0];
          low.put(parent, Math.min(low.get(parent), low.get(v)));
        }
        if (low.get(v).equals(index.get(v))) {
          List<Var> component = new ArrayList<>();
          Var w;
          do {
            w = stack.pop();
            onStack.remove(w);
            component.add(w);
          } while (w != v);
          if (component.size() > 1) {
            cyclic.addAll(component);
          }
        }
      }
    }
    return cyclic;
  }

  // a split of the computed floats that are still wide, then of the floats: split last, the
  // computed ones paired every box of a free float with the same refutation (7462: X12 =
  // sqrt(X10), X12 * X12 != X10 and a free introduced float; a time-out, UNSAT at once this way)
  @SuppressWarnings("unchecked")
  private SelectChoicePoint<T> splitThenComputed(
      SelectChoicePoint<Var> split, FloatVar[] computed) {
    if (computed.length == 0) {
      return (SelectChoicePoint<T>) split;
    }
    return (SelectChoicePoint<T>)
        new ThenSplitFloat<Var>(new SplitSelectFloat<>(store, computed, null), split);
  }

  /**
   * Adds a search on the set, integer and Boolean variables that the search on output variables
   * leaves out. Propagation alone does not guarantee that they can take values consistent with the
   * output variables, so a solution is reported only once they do. One assignment is enough: the
   * search stops at the first one, also when all solutions are requested.
   */
  @SuppressWarnings("unchecked")
  private DepthFirstSearch<T> addCompletionSearch(
      DepthFirstSearch<T> lastSearch, Set<Var> untouched) {
    DefaultSearchVars allVars = new DefaultSearchVars(dictionary);
    allVars.defaultVars();
    LinkedHashSet<IntVar> rest = new LinkedHashSet<>(Arrays.asList(allVars.getIntVars()));
    rest.addAll(Arrays.asList(allVars.getBoolVars()));
    // the untouched output variables are labelled below
    rest.removeAll(untouched);
    // the float variables whose constraints a reformulation replaced take any value; with
    // org.jacop.fz.splitComputedFloats those that a constraint computes from the others are split
    // first, while still wide, and a float MiniZinc introduced without such a definition (the f of
    // let {var float: f} in f * -f >= 0.1) is free and split as the others
    Set<Var> unused = new HashSet<>(dictionary.unusedVariables);
    unused.addAll(untouched);
    if ("false".equals(splitComputedFloats)) {
      // every float MiniZinc introduced is left to propagation, which can leave one wide enough
      // to hold no solution (h * (-h) >= 0.1 with h = 2000 x - 617)
      unused.addAll(dictionary.introducedFloatVariables());
    }
    Set<Var> computed = "false".equals(splitComputedFloats) ? Set.of() : computedHiddenFloats();
    FloatVar[] floats =
        Arrays.stream(allVars.getFloatVars())
            .filter(v -> !unused.contains(v) && !computed.contains(v))
            .toArray(FloatVar[]::new);
    computedFloats =
        Arrays.stream(allVars.getFloatVars())
            .filter(v -> !unused.contains(v) && computed.contains(v))
            .toArray(FloatVar[]::new);
    floatCompletion = null;
    completionChild = null;
    // the sets whose constraints a reformulation replaced take any value
    Set<Var> unusedSets = new HashSet<>(dictionary.unusedVariables);
    unusedSets.addAll(untouched);
    SetVar[] sets =
        Arrays.stream(allVars.getSetVars())
            .filter(v -> !unusedSets.contains(v))
            .toArray(SetVar[]::new);
    DepthFirstSearch<T> first = null;
    if (sets.length > 0) {
      // the set variables first, then the others below this search
      DepthFirstSearch<T> setCompletion = new DepthFirstSearch<>();
      if (options.debug()) {
        setCompletion.setConsistencyListener(failStatistics);
      }
      setCompletion.setSelectChoicePoint(
          (SelectChoicePoint<T>) new SimpleSelect<>(sets, null, new IndomainSetMin<>()));
      setCompletion.setPrintInfo(false);
      lastSearch.setSolutionListener(new SimpleSolutionListener<>());
      setCompletion.setSolutionListener(new CostListener<>());
      lastSearch.addChildSearch(setCompletion);
      setSearchTimeout(setCompletion);
      if (rest.isEmpty()) {
        completionSearch = setCompletion;
        completionChild = null;
        addFloatCompletion(setCompletion, floats);
        return setCompletion;
      }
      first = setCompletion;
      lastSearch = setCompletion;
    }
    if (rest.isEmpty()) {
      completionSearch = addFloatCompletion(lastSearch, floats);
      return completionSearch;
    }

    DepthFirstSearch<T> completion = new DepthFirstSearch<>();
    if (options.debug()) {
      completion.setConsistencyListener(failStatistics);
    }
    // Input order: the search only checks that one assignment exists, which any order finds, and
    // comparing domain sizes cost a scan of every unfixed variable per node (70% of the run on
    // freepizza, whose thousands of half-reified Booleans are left to it).
    SelectChoicePoint<IntVar> select =
        new SimpleSelect<>(rest.toArray(new IntVar[0]), null, new IndomainMin<>());
    completion.setSelectChoicePoint((SelectChoicePoint<T>) select);
    completion.setPrintInfo(false);
    // the completion search finds solutions now, so it prints them
    lastSearch.setSolutionListener(new SimpleSolutionListener<>());
    completion.setSolutionListener(new CostListener<>());
    lastSearch.addChildSearch(completion);
    setSearchTimeout(completion);
    addFloatCompletion(completion, floats);
    if (first == null) {
      completionSearch = completion;
      return completion;
    }
    completionSearch = first;
    completionChild = completion;
    return first;
  }

  /**
   * Adds below lastSearch a search that splits the float variables the search on output variables
   * leaves out, which propagation alone does not show to have values consistent with the rest (x =
   * y and x != y over 0..1 holds no solution but propagates). It stops at the first solution.
   *
   * @return the search, or null when there are no such variables
   */
  @SuppressWarnings("unchecked")
  private DepthFirstSearch<T> addFloatCompletion(
      DepthFirstSearch<T> lastSearch, FloatVar[] floats) {
    if (floats.length == 0 && computedFloats.length == 0) {
      return null;
    }
    // under a float objective the split only shows that a solution exists and is undone:
    // splitting a variable the cost depends on narrowed the cost below the box the search found,
    // so each completed solution improved on the last by a few floats (ex2_1_1 with its squares
    // plain variables: 1001 solutions and no proof in 30 s; with the check, the optimum in 61 s,
    // since it refutes most boxes of x that the search accepts, and 22 s without any completion)
    boolean atSolution = "solution".equals(splitComputedFloats) && computedFloats.length > 0;
    DepthFirstSearch<T> completion =
        costVariable instanceof FloatVar
            ? new FloatExtensionCheck(floats, computedFloats, atSolution)
            : atSolution ? new DepthFirstSearch<>() : new BudgetedFloatCompletion();
    if (options.debug()) {
      completion.setConsistencyListener(failStatistics);
    }
    if (atSolution && !(costVariable instanceof FloatVar)) {
      completion.setConsistencyListener(
          new ComputedFloatCheck(
              floats, computedFloats, options.debug() ? failStatistics : null, completion));
    }
    completion.setSelectChoicePoint(
        costVariable instanceof FloatVar
            ? (SelectChoicePoint<T>) new SimpleSelect<>(new IntVar[0], null, new IndomainMin<>())
            : atSolution
                ? (SelectChoicePoint<T>) new SplitSelectFloat<>(store, floats, null)
                : splitThenComputed(new SplitSelectFloat<>(store, floats, null), computedFloats));
    completion.setPrintInfo(false);
    lastSearch.setSolutionListener(new SimpleSolutionListener<>());
    completion.setSolutionListener(new CostListener<>());
    lastSearch.addChildSearch(completion);
    setSearchTimeout(completion);
    floatCompletion = completion;
    return completion;
  }

  /**
   * The first search below the completion search, which stops at its first solution: it tells it
   * that a solution exists also when it enumerated all solutions below it, for all solutions, and
   * so returns false. The completion would otherwise look for another assignment of its variables
   * and report the same solutions again.
   */
  private final class ExtensionSearch extends DepthFirstSearch<T> {
    @Override
    public boolean labeling() {
      int before = getSolutionListener().solutionsNo();
      boolean found = super.labeling();
      return found || !timeOutOccured && getSolutionListener().solutionsNo() > before;
    }
  }

  /**
   * A search over no variables that reports the solution of the searches above it once a split of
   * the given float variables, at a level of its own and undone after it, shows that they have
   * values consistent with it. The store and so the cost keep the box of the searches above.
   */
  private final class FloatExtensionCheck extends DepthFirstSearch<T> {
    private final FloatVar[] floats;
    private final FloatVar[] computed;
    private final boolean atSolution;
    // the node limit of the chain (setChainNodesOut), in the nodes getNodes() counts
    private long chainOut = Long.MAX_VALUE;
    // the nodes of the checks so far
    private long checkNodes;

    FloatExtensionCheck(FloatVar[] floats, FloatVar[] computed, boolean atSolution) {
      this.floats = floats;
      this.computed = computed;
      this.atSolution = atSolution;
    }

    /**
     * The nodes of this search and of its checks, so that a node budget of the chain counts them.
     */
    @Override
    public int getNodes() {
      return (int) Math.min(Integer.MAX_VALUE, super.getNodes() + checkNodes);
    }

    @Override
    public void setNodesOut(long out) {
      chainOut = out;
      super.setNodesOut(out);
    }

    @Override
    public boolean labeling() {
      Store s = this.store;
      int level = s.level;
      DepthFirstSearch<Var> check = new DepthFirstSearch<>();
      check.setPrintInfo(false);
      check.setAssignSolution(false);
      SimpleSolutionListener<Var> listener = new SimpleSolutionListener<>();
      listener.searchAll(false);
      check.setSolutionListener(listener);
      if (atSolution) {
        check.setConsistencyListener(new ComputedFloatCheck(floats, computed, null, check));
      }
      boolean keepBox = !"false".equals(splitComputedFloats);
      if (keepBox) {
        // the box the check finds narrows the node, so the printed floats and the cost recorded
        // are those of a box with a solution, not of the wider box above it
        List<Var> boxed = new ArrayList<>(Arrays.asList(floats));
        boxed.addAll(Arrays.asList(computed));
        listener.setVariables(boxed);
      }
      int to = options.getRemainingTimeOut();
      if (to > 0) {
        check.setTimeOutMilliseconds(to);
      }
      // the check stops at its own budget or at what is left of the budget of the chain
      long left = chainOut == Long.MAX_VALUE ? Long.MAX_VALUE : Math.max(0, chainOut - getNodes());
      boolean ownBudget = FLOAT_CHECK_NODES < left;
      check.setNodesOut(Math.min(FLOAT_CHECK_NODES, left));
      boolean extended;
      s.setLevel(level + 1);
      try {
        SelectChoicePoint<Var> split = new SplitSelectFloat<>(s, floats, null);
        extended =
            check.labeling(
                s,
                computed.length == 0 || atSolution
                    ? split
                    : new ThenSplitFloat<>(new SplitSelectFloat<>(s, computed, null), split));
      } finally {
        s.removeLevel(level + 1);
        s.setLevel(level);
        checkNodes += check.getNodes();
      }
      if (check.timeOutOccured) {
        if (ownBudget && check.getNodes() > FLOAT_CHECK_NODES && options.timeLeft()) {
          // the box is not reported, and the search above goes on without it
          floatCheckGaveUp = true;
          return false;
        }
        // the time-out, or the node budget of the chain
        timeOutOccured = true;
        return false;
      }
      if (extended && keepBox && !listener.assignSolution(s, 0)) {
        return false;
      }
      return extended && super.labeling();
    }
  }

  /**
   * The search that splits the float variables a search on output variables leaves out, below one
   * node of it, within a node budget of its own (FLOAT_CHECK_NODES) on top of any budget of the
   * chain: a node it does not decide within it is not reported and the search above goes on.
   */
  private final class BudgetedFloatCompletion extends DepthFirstSearch<T> {
    // the node limit of the chain (setChainNodesOut)
    private long chainOut = Long.MAX_VALUE;

    @Override
    public void setNodesOut(long out) {
      chainOut = out;
      super.setNodesOut(out);
    }

    @Override
    public boolean labeling() {
      long own = getNodes() + FLOAT_CHECK_NODES;
      boolean ownBudget = own < chainOut;
      super.setNodesOut(Math.min(own, chainOut));
      try {
        boolean found = super.labeling();
        if (!found && timeOutOccured && ownBudget && getNodes() > own && options.timeLeft()) {
          floatCheckGaveUp = true;
          timeOutOccured = false;
          return false;
        }
        return found;
      } finally {
        super.setNodesOut(chainOut);
      }
    }
  }

  /**
   * Accepts a node of a completion search once its float variables are split only when the computed
   * floats still wider than the precision have a box consistent with it: a find-one split of them
   * at a level of its own, whose box then narrows the node. The nodes above the box pass unchecked.
   */
  private final class ComputedFloatCheck implements ConsistencyListener {
    private final FloatVar[] floats;
    private final FloatVar[] computed;
    private final ConsistencyListener statistics;
    private final DepthFirstSearch<?> owner;

    ComputedFloatCheck(
        FloatVar[] floats,
        FloatVar[] computed,
        ConsistencyListener statistics,
        DepthFirstSearch<?> owner) {
      this.floats = floats;
      this.computed = computed;
      this.statistics = statistics;
      this.owner = owner;
    }

    @Override
    public boolean executeAfterConsistency(boolean consistent) {
      if (statistics != null) {
        consistent = statistics.executeAfterConsistency(consistent);
      }
      if (!consistent) {
        return false;
      }
      for (FloatVar v : floats) {
        if (!v.singleton()) {
          return true;
        }
      }
      List<FloatVar> wide = new ArrayList<>();
      for (FloatVar v : computed) {
        if (!v.singleton()) {
          wide.add(v);
        }
      }
      if (wide.isEmpty()) {
        return true;
      }
      DepthFirstSearch<Var> check = new DepthFirstSearch<>();
      check.setPrintInfo(false);
      check.setAssignSolution(false);
      SimpleSolutionListener<Var> listener = new SimpleSolutionListener<>();
      listener.searchAll(false);
      check.setSolutionListener(listener);
      int to = options.getRemainingTimeOut();
      if (to > 0) {
        check.setTimeOutMilliseconds(to);
      }
      int level = store.level;
      store.setLevel(level + 1);
      boolean found;
      try {
        found =
            check.labeling(
                store, new SplitSelectFloat<>(store, wide.toArray(new FloatVar[0]), null));
      } finally {
        store.removeLevel(level + 1);
        store.setLevel(level);
      }
      if (check.timeOutOccured) {
        // a check cut short shows no box and refutes none: the search it belongs to is not
        // complete
        owner.timeOutOccured = true;
        return false;
      }
      // the box found narrows the node, so the printed floats are those of the box and not any
      // point of the wider box that holds it
      return found && listener.assignSolution(store, 0);
    }

    @Override
    public void setChildrenListeners(ConsistencyListener[] children) {
      throw new UnsupportedOperationException("a computed float check has no children");
    }

    @Override
    public void setChildrenListeners(ConsistencyListener child) {
      throw new UnsupportedOperationException("a computed float check has no children");
    }
  }

  private boolean shouldUseDefaultSearchVars(
      IntVar[] intVars, BooleanVar[] boolVars, SetVar[] setVars, FloatVar[] floatVars) {
    return (intVars.length == 0
            && boolVars.length == 0
            && setVars.length == 0
            && floatVars.length == 0)
        || (options.complementarySearch() && !options.getAll())
        // all solutions of a satisfaction model are told apart by the outputs, which free search
        // without its own engine (relax_and_reconstruct, --free-engine legacy) then labels first
        // and completes once: labelling every variable printed an output once per assignment of
        // the hidden variables
        || options.freeSearch() && (!options.getAll() || costVariable != null);
  }

  private boolean noSearchVariables(
      IntVar[] intVars, BooleanVar[] boolVars, SetVar[] setVars, FloatVar[] floatVars) {
    return intVars.length == 0
        && boolVars.length == 0
        && setVars.length == 0
        && floatVars.length == 0;
  }

  private void handleTrivialSolution() {
    if (!sat.collectedClauses().isEmpty()) {
      postCollectedClauses();
      if (!rootConsistency()) {
        printAnswer(
            () ->
                IO.println(
                    clampedDomainsHideSolutions()
                        ? "=====UNKNOWN====="
                        : "=====UNSATISFIABLE====="));
        throw new TrivialSolution();
      }
    }
    try {
      printSolution();
    } catch (NumberSolutionsReached _) {
      // -n reached with the only solution there is: the searches catch it, so here too
    }

    // as the end of a search, the answer is printed once, by this or by the shutdown hook
    printAnswer(
        () -> {
          if (lastSolution != null) {
            helperSolutionPrinter(lastSolution.toString());
          }

          if ((options.getAll() || costVariable != null)
              && (costVariable != null
                  ? clampedDomainsKeepOptimum()
                  : !clampedDomainsCutSolutions())) {
            IO.println(SEPARATOR_LINE);
          }

          if (options.getStatistics()) {
            IO.println(buildTrivialSolutionStatsLine());
          }
        });
    throw new TrivialSolution();
  }

  private String buildTrivialSolutionStatsLine() {
    return "%%%mzn-stat: variables="
        + (store.size() + dictionary.getNumberBoolVariables() - dictionary.constantTable.size())
        + "\n%%%mzn-stat: propagators="
        + initNumberConstraints
        + "\n\n%%%mzn-stat: initTime="
        + getInitTime_ms() / 1000.0
        + "\n%%%mzn-stat: solveTime=0"
        + "\n%%%mzn-stat: nodes=0"
        + "\n%%%mzn-stat: propagations="
        + store.numberConsistencyCalls
        + "\n%%%mzn-stat: restarts=0"
        + "\n%%%mzn-stat: failures=0"
        + "\n%%%mzn-stat: peakDepth=0"
        + "\n%%%mzn-stat: solutions=1"
        + "\n%%%mzn-stat-end";
  }

  @SuppressWarnings("unchecked")
  void run_sequence_search(int solveKind, SimpleNode kind, SearchItem<T> si) {

    if (si.getSearchItems().isEmpty()) {
      // every annotation in the sequence was ignored
      run_single_search(solveKind, kind, null);
      return;
    }

    singleSearch = false;
    this.si = si;

    if (solveKind == 1) {
      minimize = true;
    }

    if (options.debug()) {
      printSolveKindDebug(solveKind, kind, si);
    }

    DepthFirstSearch<T> masterLabel = null;
    DepthFirstSearch<T> last_search = null;
    SelectChoicePoint<T> masterSelect = null;
    listSeqSearches = new ArrayList<>();

    for (int i = 0; i < si.getSearchItems().size(); i++) {
      if (i == 0) {
        masterLabel = sub_search(si.getSearchItems().get(i), null, true);
        last_search = getLastSearch(masterLabel);
        masterSelect = variableSelection;
        if (!printSearchInfo) {
          masterLabel.setPrintInfo(false);
        }
      } else {
        last_search = addChildSequenceSearch(si.getSearchItems().get(i), last_search);
      }
    }

    Var costVar = null;
    if (solveKind > 0) {
      costVar = setupCostVariable(kind, solveKind);
    }

    DepthFirstSearch<T>[] complementarySearch = setSubSearchForAll(last_search, options);
    for (DepthFirstSearch<T> aComplementarySearch : complementarySearch) {
      if (aComplementarySearch != null) {
        listSeqSearches.add(aComplementarySearch);
        if (!printSearchInfo) {
          aComplementarySearch.setPrintInfo(false);
        }
      }
    }

    result = false;
    optimization = solveKind > 0;

    long currentTime = timer.getCpuTime();
    initTime = currentTime - startCpu;
    startCpu = currentTime;

    setSearchTimeout(listSeqSearches);

    if (si.exploration() == null || COMPLETE.equals(si.exploration())) {
      FloatDomain.intervalPrint(options.getInterval()); // print intervals for float variables

      ensureAllSolutionsIfRequested(masterLabel, solveKind);

      String solveType = resolveSolveTypeForSequenceSearch(solveKind);

      label = masterLabel;
      result = executeSearch(masterLabel, masterSelect, costVar, solveType);
      if (!options.runSearch()) {
        return;
      }
    } else {
      throw new IllegalArgumentException(
          "Not recognized or supported "
              + si.exploration()
              + " search explorarion strategy ; compilation aborted");
    }

    printAnswer(
        () -> {
          if (!options.getAll() && lastSolution != null) {
            helperSolutionPrinter(lastSolution.toString());
          }

          printStatisticsForSeqSearch(false, result);
        });
  }

  /**
   * Handles option -a. For satisfaction problems it asks for all solutions, which restart search
   * cannot enumerate; -a and -n N search without restarts instead, unless on_restart built-ins
   * restrict the runs. For optimization it only prints every improving solution, which restart
   * search does as it finds them, so the search itself is left as it is.
   */
  private void ensureAllSolutionsIfRequested(DepthFirstSearch<T> masterLabel, int solveKind) {
    if (!options.getAll()) {
      return;
    }
    if (restartCalculator != null) {
      // the FreeSearch engine finds all solutions without restarts
      if (solveKind == 0 && !useFreeSearchEngine(null) && dictionary.onRestart == null) {
        // -a asks for all solutions and -n N for at most N, which the search without restarts
        // finds: the restarts only change the order of the search (an on_restart built-in would
        // change its space)
        restartCalculator = null;
        searchForAll(masterLabel);
        return;
      }
      if (solveKind == 0 && !useFreeSearchEngine(null)) {
        throw new IllegalArgumentException(
            "Flatzinc option for search for all solutions (-a) cannot be used in restart search"
                + " of a satisfaction problem.");
      }
      return;
    }
    searchForAll(masterLabel);
  }

  private String resolveSolveTypeForSequenceSearch(int solveKind) {
    return switch (solveKind) {
      case 0 -> SATISFY;
      case 1 -> {
        for (Search<T> seqSearch : listSeqSearches) {
          seqSearch.setOptimize(true);
        }
        yield MINIMIZE_LITERAL;
      }
      case 2 -> {
        for (Search<T> seqSearch : listSeqSearches) {
          seqSearch.setOptimize(true);
        }
        yield MAXIMIZE_LITERAL;
      }
      default ->
          throw new IllegalArgumentException(
              "Not recognized or supported search strategy; compilation aborted");
    };
  }

  private DepthFirstSearch<T> addChildSequenceSearch(
      SearchItem<T> item, DepthFirstSearch<T> lastSearch) {
    DepthFirstSearch<T> localLabel = sub_search(item, lastSearch, false);
    lastSearch.addChildSearch(localLabel);
    DepthFirstSearch<T> newLast = getLastSearch(localLabel);
    if (!printSearchInfo) {
      newLast.setPrintInfo(false);
    }
    return newLast;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> getLastSearch(DepthFirstSearch<T> s) {
    DepthFirstSearch<T> ns = s;
    DepthFirstSearch<T> lastNotNullSearch;

    do {

      lastNotNullSearch = ns;

      // find next search
      if (ns.childSearches == null) {
        ns = null;
      } else {
        ns = (DepthFirstSearch<T>) ns.childSearches[0];
      }
    } while (ns != null);

    return lastNotNullSearch;
  }

  void printStatisticsForSeqSearch(boolean interrupted, boolean result) {

    printLinearRelaxationStatistics();
    printCostNetworkStatistics();
    printFixedFirstStatistics();

    if (lcg != null || pureSat != null) {
      printLcgStatistics(interrupted);
      return;
    }

    if (listSeqSearches == null) {
      IO.println("%% =====INTERRUPTED=====\n%% Model not yet posed..");
      return;
    }

    boolean timeoutOccurred = anyTimeOutOccured(listSeqSearches);
    printResultStatus(
        interrupted,
        result,
        timeoutOccurred,
        !heuristicSeqSearch && (rs == null || !rs.restartsLimitReached()));

    if (options.getStatistics()) {
      // each search of the sequence counts the solutions of its own phase, so count the
      // solutions that were reported instead
      printStatisticsOutput(numberSolutions);
    }
  }

  private static boolean belowPrioritySearch(Search<?> search) {
    DepthFirstSearch<?> s = (DepthFirstSearch<?>) search;
    while (s.masterSearch instanceof DepthFirstSearch<?> master) {
      if (master instanceof PrioritySearch
          && (master.childSearches == null || !Arrays.asList(master.childSearches).contains(s))) {
        return true;
      }
      s = master;
    }
    return false;
  }

  private int[] gatherSequenceSearchStats() {
    int nodes = 0;
    int wrong = 0;
    int depth = 0;
    int solutions = 0;
    for (Search<T> searchLabel : listSeqSearches) {
      if (belowPrioritySearch(searchLabel)) {
        // the statistics of a priority search are those of its sub-searches already
        continue;
      }
      nodes += searchLabel.getNodes();
      wrong += searchLabel.getWrongDecisions();
      depth += searchLabel.getMaximumDepth();
      solutions += searchLabel.getSolutionListener().solutionsNo();
    }
    return new int[] {nodes, wrong, depth, solutions};
  }

  /**
   * The propagations of the search: the calls of the store's propagators and, with lazy clause
   * generation, the literals JaSAT propagates on its clauses. Under --lcg a constraint posted as
   * clauses (regular rows of nonogram, for example) propagates in JaSAT only, so the calls of the
   * store alone stay at the root's count.
   */
  private long propagations() {
    long calls = store.numberConsistencyCalls;
    return lcgSat() != null ? calls + lcgSat().propagations : calls;
  }

  /**
   * The nodes of the search so far, over every engine that searched: the decisions of LCG (or of
   * the SAT solver of a model of clauses), or of LCG before it gave way to search without learning,
   * the nodes of free search (its slices between runs of LCG included) and those of the searches of
   * the annotation (fixed search, or its slice before LCG). The statistics after each solution (-v)
   * and at the end both report it: the ones after each solution counted the annotation's searches
   * alone, which LCG and free search do not use, so they read 0.
   */
  private long searchNodes() {
    CdclSolver solver = lcgSat();
    long nodes = 0;
    if (solver != null) {
      nodes += solver.decisions;
    } else if (slowLcg != null) {
      nodes += slowLcg.decisions();
    }
    if (freeSearch != null) {
      nodes += freeSearch.getNodes();
    }
    if (singleSearch && label != null && finalSearch != null) {
      nodes += gatherSingleSearchStats()[0];
    } else if (listSeqSearches != null) {
      nodes += gatherSequenceSearchStats()[0];
    }
    return nodes;
  }

  /**
   * The failures and the peak depth of the search so far, over the same engines as {@link
   * #searchNodes}: the conflicts and peak decision level of LCG (or of LCG before it gave way), the
   * failures and depth of free search and those of the searches of the annotation (the search
   * without learning that LCG's taste or slow check handed over to included). Failures add up over
   * the engines; the depth is the largest of them.
   *
   * @return the failures and the peak depth
   */
  private long[] searchFailuresAndDepth() {
    CdclSolver solver = lcgSat();
    long failures = 0;
    long depth = 0;
    if (solver != null) {
      failures += solver.conflicts;
      depth = solver.peakSearchDepth;
    } else if (slowLcg != null) {
      failures += slowLcg.conflicts();
      depth = slowLcg.peakSearchDepth();
    }
    if (freeSearch != null) {
      failures += freeSearch.getFailures();
      depth = Math.max(depth, freeSearch.getMaxDepth());
    }
    int[] stats = null;
    if (singleSearch && label != null && finalSearch != null) {
      stats = gatherSingleSearchStats();
    } else if (listSeqSearches != null) {
      stats = gatherSequenceSearchStats();
    }
    if (stats != null) {
      failures += stats[1];
      depth = Math.max(depth, stats[2]);
    }
    return new long[] {failures, depth};
  }

  /**
   * Prints the common statistics output block shared by every search: nodes ({@link #searchNodes}),
   * failures and peak depth ({@link #searchFailuresAndDepth}) over the same engines.
   *
   * @param solutions total solutions found.
   */
  private void printStatisticsOutput(int solutions) {
    // nodes, failures and depth over the same engines, so that they describe one search
    long nodes = searchNodes();
    long[] failuresAndDepth = searchFailuresAndDepth();
    long wrong = failuresAndDepth[0];
    long depth = failuresAndDepth[1];
    long restarts = rs != null ? rs.restarts() : 0;
    if (freeSearch != null) {
      restarts = freeSearch.getRestarts();
    }
    if (lcgSat() != null) {
      restarts = lcgSat().restarts;
    }

    IO.println(
        "%%%mzn-stat: variables="
            + nf.format(
                (long) store.size()
                    + dictionary.getNumberBoolVariables()
                    - dictionary.constantTable.size())
            + "\n%%%mzn-stat: propagators="
            + nf.format((long) initNumberConstraints - 1)
            + "\n\n%%%mzn-stat: initTime="
            + nf.format(getInitTime_ms() / 1000.0)
            + "\n%%%mzn-stat: solveTime="
            + nf.format(getSearchTime_ms() / 1000.0)
            + "\n%%%mzn-stat: nodes="
            + nf.format(nodes)
            + "\n%%%mzn-stat: restarts="
            + nf.format(restarts)
            + "\n%%%mzn-stat: propagations="
            + nf.format(propagations())
            + "\n%%%mzn-stat: failures="
            + nf.format(wrong)
            + "\n%%%mzn-stat: peakDepth="
            + nf.format(depth)
            + "\n%%%mzn-stat: solutions="
            + nf.format(solutions)
            + (freeSearch != null && freeSearch.getNogoods() > 0
                ? "\n%%%mzn-stat: nogoods=" + nf.format(freeSearch.getNogoods())
                : "")
            + peakMemory()
            + (options.searchStatistics() ? searchStatistics() : "")
            + "\n%%%mzn-stat-end");

    if (options.debug()) {
      String s = "% " + failStatistics.toString();
      IO.println(s.replace("\n", "\n% "));
    }
  }

  /** The peak memory of the JVM's heap and non-heap pools, in Mbytes, as the standard peakMem. */
  private String peakMemory() {
    long bytes = 0;
    for (MemoryPoolMXBean pool : ManagementFactory.getMemoryPoolMXBeans()) {
      MemoryUsage peak = pool.getPeakUsage();
      if (peak != null) {
        bytes += peak.getUsed();
      }
    }
    return "\n%%%mzn-stat: peakMem=" + nf.format(bytes / (1024.0 * 1024.0));
  }

  /** The statistics of free search, LNS and local search beyond the standard ones. */
  private String searchStatistics() {
    return (freeSearch != null && freeSearch.getProbes() > 0
            ? "\n%%%mzn-stat: objectiveProbes="
                + nf.format(freeSearch.getProbes())
                + "\n%%%mzn-stat: objectiveProbesRefuted="
                + nf.format(freeSearch.getProbesRefuted())
                + "\n%%%mzn-stat: objectiveProbeFailures="
                + nf.format(freeSearch.getProbeFailures())
            : "")
        + lnsStatistics(freeLns)
        + localSearchStatistics()
        + impactStatistics()
        + (distinctOutputs != null && !printsDistinct ? distinctOutputs.statistics() : "");
  }

  /** The probes and observations of the searches with the impact heuristic, if any. */
  private String impactStatistics() {
    if (annotatedSearch == null) {
      return "";
    }
    List<ImpactsBase> all = new ArrayList<>();
    annotatedSearch.collectImpacts(all);
    if (all.isEmpty()) {
      return "";
    }
    long probes = 0;
    long failed = 0;
    long observations = 0;
    long time = 0;
    long nodes = 0;
    for (ImpactsBase i : all) {
      nodes += i.nodeImpactNodes;
      probes += i.probes;
      failed += i.failedProbes;
      observations += i.observations;
      time += i.probeTime;
    }
    return "\n%%%mzn-stat: impactProbes="
        + nf.format(probes)
        + "\n%%%mzn-stat: impactProbesFailed="
        + nf.format(failed)
        + "\n%%%mzn-stat: impactProbeTime="
        + nf.format(time / 1e9)
        + "\n%%%mzn-stat: impactObservations="
        + nf.format(observations)
        + (nodes > 0 ? "\n%%%mzn-stat: impactNodeImpactNodes=" + nf.format(nodes) : "");
  }

  /**
   * Returns the search time in milliseconds.
   *
   * @return the search time in milliseconds
   */
  double getSearchTime_ms() {
    searchTime = timer.getCpuTime() - startCpu;
    return searchTime / 1_000_000.0;
  }

  /**
   * Returns the initialization time in milliseconds.
   *
   * @return the initialization time in milliseconds
   */
  double getInitTime_ms() {
    return initTime / 1_000_000.0;
  }

  /**
   * Checks if any timeout occurred in the list of searches.
   *
   * @param listSeqSearches the list of searches to check
   * @return true if any timeout occurred, false otherwise
   */
  boolean anyTimeOutOccured(ArrayList<Search<T>> listSeqSearches) {

    for (Search<T> listSeqSearche : listSeqSearches) {
      if (((DepthFirstSearch<T>) listSeqSearche).timeOutOccured) {
        return true;
      }
    }
    return false;
  }

  DepthFirstSearch<T> sub_search(SearchItem<T> si, DepthFirstSearch<T> l, boolean master) {
    return switch (si.type()) {
      case INT_SEARCH, BOOL_SEARCH -> subSearchIntOrBool(si, master);
      case SET_SEARCH -> subSearchSet(si, master);
      case PRIORITY_SEARCH -> subSearchPriority(si);
      case WARM_START -> subSearchWarmStart(si, master);
      case SEQ_SEARCH -> subSearchSeq(si, l);
      case FLOAT_SEARCH -> subSearchFloat(si, master);
      default -> subSearchDefault();
    };
  }

  private DepthFirstSearch<T> subSearchIntOrBool(SearchItem<T> si, boolean master) {
    DepthFirstSearch<T> localLabel = int_search(si);
    if (!master) {
      localLabel.setSelectChoicePoint(variableSelection);
    }
    heuristicSeqSearch |= applyHeuristicSearch(localLabel, si);
    listSeqSearches.add(localLabel);
    localLabel.setPrintInfo(false);
    return localLabel;
  }

  private DepthFirstSearch<T> subSearchSet(SearchItem<T> si, boolean master) {
    DepthFirstSearch<T> localLabel = set_search(si);
    if (!master) {
      localLabel.setSelectChoicePoint(variableSelection);
    }
    heuristicSeqSearch |= applyHeuristicSearch(localLabel, si);
    listSeqSearches.add(localLabel);
    localLabel.setPrintInfo(false);
    return localLabel;
  }

  private DepthFirstSearch<T> subSearchPriority(SearchItem<T> si) {
    DepthFirstSearch<T> localLabel = priority_search(si);
    listSeqSearches.add(localLabel);
    return localLabel;
  }

  private DepthFirstSearch<T> subSearchWarmStart(SearchItem<T> si, boolean master) {
    DepthFirstSearch<T> localLabel = warm_start_search(si);
    if (!master) {
      localLabel.setSelectChoicePoint(variableSelection);
    }
    listSeqSearches.add(localLabel);
    return localLabel;
  }

  private DepthFirstSearch<T> subSearchSeq(SearchItem<T> si, DepthFirstSearch<T> lastSearch) {
    DepthFirstSearch<T> label = null;
    SelectChoicePoint<T> firstSelect = null;
    for (int i = 0; i < si.getSearchItems().size(); i++) {
      DepthFirstSearch<T> label_seq = sub_search(si.getSearchItems().get(i), lastSearch, false);
      if (i == 0) {
        label = label_seq;
        firstSelect = variableSelection;
      } else {
        lastSearch.addChildSearch(label_seq);
      }
      lastSearch = getLastSearch(label_seq);
    }
    // the selection of the first search, which a caller labelling the returned search with
    // variableSelection (run_sequence_search) must use, not the one of the last search
    if (label != null) {
      variableSelection = firstSelect;
    }
    return label;
  }

  private DepthFirstSearch<T> subSearchFloat(SearchItem<T> si, boolean master) {
    DepthFirstSearch<T> localLabel = float_search(si);
    if (!master) {
      localLabel.setSelectChoicePoint(variableSelection);
    }
    heuristicSeqSearch |= applyHeuristicSearch(localLabel, si);
    listSeqSearches.add(localLabel);
    localLabel.setPrintInfo(false);
    return localLabel;
  }

  private DepthFirstSearch<T> subSearchDefault() {
    DepthFirstSearch<T>[] ls = setSubSearchForAll(null, options);
    if (ls[0] != null) {
      return ls[0];
    }
    if (ls[1] != null) {
      return ls[1];
    }
    if (ls[2] != null) {
      return ls[2];
    }
    if (ls[3] != null) {
      return ls[3];
    }
    return null;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> int_search(SearchItem<T> si) {

    variableSelection = (SelectChoicePoint<T>) si.getIntSelect();
    DepthFirstSearch<T> label = new DepthFirstSearch<>();
    label.setAssignSolution(false);

    if (options.debug()) {
      label.setConsistencyListener(failStatistics);
    }

    return label;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> warm_start_search(SearchItem<T> si) {

    variableSelection = (SelectChoicePoint<T>) si.getWarmStartSelect();
    DepthFirstSearch<T> label = new DepthFirstSearch<>();
    label.setAssignSolution(false);
    label.setPrintInfo(false);

    if (options.debug()) {
      label.setConsistencyListener(failStatistics);
    }

    return label;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> set_search(SearchItem<T> si) {

    variableSelection = (SelectChoicePoint<T>) si.getSetSelect();
    DepthFirstSearch<T> label = new DepthFirstSearch<>();
    label.setAssignSolution(false);

    if (options.debug()) {
      label.setConsistencyListener(failStatistics);
    }

    return label;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> float_search(SearchItem<T> si) {
    variableSelection = (SelectChoicePoint<T>) si.getFloatSelect();
    DepthFirstSearch<T> label = new DepthFirstSearch<>();
    label.setAssignSolution(false);

    if (options.debug()) {
      label.setConsistencyListener(failStatistics);
    }

    if (options.precision()) {
      label.setInitializeListener(new PrecisionSetting(options.getPrecision()));
    } else {
      label.setInitializeListener(new PrecisionSetting(si.precision));
    }
    double precision = options.precision() ? options.getPrecision() : si.precision;
    if (precision > 0) {
      floatSearchPrecision = Math.min(floatSearchPrecision, precision);
    }
    label.setExitListener(new PrecisionRestore(label));
    attachFloatCid(label, si.vars());

    return label;
  }

  /**
   * The variable choice of free search over float variables: the largest domain first, the
   * variables MiniZinc introduced last ({@link DecisionFirstFloat}). System property
   * org.jacop.fz.floatDecisionFirst=false gives the largest domain over all of them.
   */
  private ComparatorVariable<Var> freeFloatChoice() {
    if (!FLOAT_DECISION_FIRST || dictionary.introducedFloatVariables().isEmpty()) {
      return new LargestDomainFloat<>();
    }
    return new DecisionFirstFloat<>(dictionary.introducedFloatVariables());
  }

  /**
   * Adds the 3BCID contractor ({@link FloatCid}) and the interval Newton contractor ({@link
   * FloatNewton}) over the float variables of a search. System property org.jacop.floats.newton
   * (true or false) chooses Newton, by default on for satisfaction problems only. System property
   * org.jacop.floats.cid is "s3b[,variablesPerNode]"; without it satisfaction problems use "10"
   * (all variables at every node) and optimisation problems none, and "off" turns it off.
   */
  private void attachFloatCid(DepthFirstSearch<T> label, Var[] vars) {
    FloatVar[] floats =
        Arrays.stream(vars).filter(FloatVar.class::isInstance).toArray(FloatVar[]::new);
    if (floats.length == 0) {
      return;
    }
    String spec = System.getProperty("org.jacop.floats.cid");
    if (spec == null || spec.isBlank()) {
      spec = solveKind == 0 ? "10" : "off";
    }
    if (!"off".equals(spec.trim())) {
      String[] p = spec.split(",");
      FloatCid cid =
          new FloatCid(
              store,
              floats,
              Integer.parseInt(p[0].trim()),
              p.length > 1 ? Integer.parseInt(p[1].trim()) : floats.length);
      chainListener(label, cid);
    }
    String newtonSpec = System.getProperty("org.jacop.floats.newton");
    if (newtonSpec == null || newtonSpec.isBlank()) {
      newtonSpec = solveKind == 0 ? "true" : "false";
    }
    if (Boolean.parseBoolean(newtonSpec.trim())) {
      FloatNewton newton = new FloatNewton(store, floats);
      if (newton.isSquare()) {
        chainListener(label, newton);
      }
    }
  }

  /** Makes the listener the first consistency listener of the search, ahead of the existing one. */
  private void chainListener(DepthFirstSearch<T> label, ConsistencyListener listener) {
    if (label.getConsistencyListener() != null) {
      listener.setChildrenListeners(label.getConsistencyListener());
    }
    label.setConsistencyListener(listener);
  }

  @SuppressWarnings("unchecked")
  private DepthFirstSearch<T> createPrioritySubSearch(SearchItem<T> s) {
    return switch (s.searchType) {
      case INT_SEARCH, BOOL_SEARCH -> withSelect(int_search(s));
      case SET_SEARCH -> withSelect(set_search(s));
      case FLOAT_SEARCH -> withSelect(float_search(s));
      // a warm_start (or warm_start_array) is a search over its hinted variables, as in seq_search
      case WARM_START -> withSelect(warm_start_search(s));
      // a seq_search or a priority_search already has the heuristics of its own sub-searches
      case SEQ_SEARCH -> {
        DepthFirstSearch<T> sub = sub_search(s, null, false);
        DepthFirstSearch<T> ns = sub;
        do {
          ns.setPrintInfo(false);
          ns = ns.childSearches == null ? null : (DepthFirstSearch<T>) ns.childSearches[0];
        } while (ns != null);
        yield sub;
      }
      case PRIORITY_SEARCH -> priority_search(s);
      default ->
          throw new RuntimeException(
              "Error: Not supported search type "
                  + s.searchType
                  + "in priority_search; execution aborted");
    };
  }

  private DepthFirstSearch<T> withSelect(DepthFirstSearch<T> label) {
    label.setSelectChoicePoint(variableSelection);
    return label;
  }

  @SuppressWarnings("unchecked")
  DepthFirstSearch<T> priority_search(SearchItem<T> si) {

    DepthFirstSearch<T>[] searches = buildPrioritySearchesArray(si.getSearchItems());

    SearchItem.ComparatorsVar<IntVar> vs = si.getVarSelect();
    PrioritySearch<T> localLabel =
        new PrioritySearch<>(
            (T[]) si.vars(),
            (ComparatorVariable<T>) vs.v1,
            (ComparatorVariable<T>) (si.tieBreakingInt == null ? vs.v2 : si.tieBreakingInt),
            searches);
    localLabel.setPrintInfo(false);
    localLabel.setAssignSolution(false);
    double coarsest = options.precision() ? 0 : coarsestPrecision(si.getSearchItems(), 0);
    if (coarsest > finestPrecision(si.getSearchItems(), Double.POSITIVE_INFINITY)) {
      // the priority search records its solution below the node of its last sub-search, at the
      // precision of that one, while a float search of a coarser precision split its variables
      // only down to its own: "Variable is not grounded in the solution"
      localLabel.setSolutionListener(new CoarsePrecisionRecord<>(coarsest));
    }

    configurePriorityLabel(localLabel, searches);
    return localLabel;
  }

  private DepthFirstSearch<T>[] buildPrioritySearchesArray(ArrayList<SearchItem<T>> items) {
    DepthFirstSearch<T>[] searches = new DepthFirstSearch[items.size()];
    int i = 0;
    for (SearchItem<T> s : items) {
      DepthFirstSearch<T> subSearch = createPrioritySubSearch(s);
      subSearch.setPrintInfo(false);
      searches[i++] = subSearch;
    }
    return searches;
  }

  private void configurePriorityLabel(PrioritySearch<T> label, DepthFirstSearch<T>[] searches) {
    if (options.debug()) {
      label.setConsistencyListener(failStatistics);
    }
    setSearchTimeout(label);
    int to = options.getRemainingTimeOut();
    if (to > 0) {
      for (DepthFirstSearch<T> s : searches) {
        s.setTimeOutMilliseconds(to);
      }
    }
    if (options.getNumberSolutions() > 0) {
      // printSolution stops the search at the requested number of solutions; the priority search
      // cannot count them itself, since its child searches' listeners count each other's solutions
      label.setSolutionLimit(Integer.MAX_VALUE);
    }
  }

  @SuppressWarnings("unchecked")
  // the values of the variables joined out of the model, for the solution being printed
  private Map<Var, Integer> eliminatedValues = Map.of();

  private void appendVariableOutput(StringBuffer printBuffer, Var v) {
    Integer eliminated = eliminatedValues.get(v);
    if (eliminated != null) {
      printBuffer.append(v.id()).append(" = ");
      if (v instanceof BooleanVar) {
        printBuffer.append(eliminated == 1);
      } else {
        printBuffer.append(eliminated);
      }
      printBuffer.append(";\n");
    } else if (v instanceof BooleanVar var1) {
      printBuffer.append(v.id()).append(" = ");
      if (v.singleton()) {
        switch (var1.value()) {
          case 0 -> printBuffer.append("false");
          case 1 -> printBuffer.append("true");
          default -> printBuffer.append(v.dom());
        }
      } else {
        printBuffer.append("false..true");
      }
      printBuffer.append(";\n");
    } else if (v instanceof SetVar setVar) {
      printBuffer.append(v.id()).append(" = ");
      if (v.singleton()) {
        IntDomain glb = setVar.dom().glb();
        if (glb.getSize() > 0 && glb.getSize() == glb.max() - glb.min() + 1) {
          printBuffer.append(glb.min()).append("..").append(glb.max());
        } else {
          printBuffer.append("{");
          for (ValueEnumeration e = glb.valueEnumeration(); e.hasMoreElements(); ) {
            printBuffer.append(e.nextElement());
            if (e.hasMoreElements()) {
              printBuffer.append(", ");
            }
          }
          printBuffer.append("}");
        }
      } else {
        printBuffer.append(v.dom().toString());
      }
      printBuffer.append(";\n");
    } else if (v instanceof FloatVar f && OutputArrayAnnotation.withinPrecision(f) != null) {
      // a domain of several intervals within the precision together is printed as a value
      printBuffer
          .append(v.id())
          .append(" = ")
          .append(OutputArrayAnnotation.withinPrecision(f))
          .append(";\n");
    } else if (v instanceof IntVar x && v.singleton() && output.outputScale(v.id()) != 1) {
      // the variable holds the objective divided by the scale (ObjectiveScaling)
      printBuffer
          .append(v.id())
          .append(" = ")
          .append(x.value() * output.outputScale(v.id()))
          .append(";\n");
    } else {
      printBuffer.append(v).append(";\n");
    }
  }

  @SuppressWarnings("unchecked")
  void printSolution() {

    StringBuffer printBuffer = new StringBuffer();
    if (costVariable instanceof IntVar cost && cost.singleton()) {
      // also without a solver: the LCG statistics print this cost after search without learning
      // that ran before LCG (fixedSearchFirst) or after it gave way (releaseSlowLcg)
      lcgLastCost = cost.value();
      if (lcg != null) {
        int previous = bestPrintedCost.get();
        if (cost.value() < previous) {
          synchronized (lcgImprovements) {
            lcgImprovements.addLast(new long[] {lcg.sat().now(), previous});
          }
        }
      }
      bestPrintedCost.accumulateAndGet(cost.value(), Math::min);
    }
    if (costVariable != null) {
      // a variable declared without bounds at the end of JaCoP's float range, which is no bound
      // of the model, in the best solution: the objective (g4 = -6 / g1^3 maximised as g1 tends
      // to 0), or a variable it depends on (o = 0.5 * x minimised), may have better values beyond
      // the range. A better solution within the range clears it (maximize y1 with atanh(y1)
      // first at y1 = -1). The float relaxation may still prove it optimal
      // (relaxationProvesBest)
      if (costVariable instanceof FloatVar cost) {
        floatAtRangeEndCost = cost.max();
      }
      floatAtRangeEnd = unboundedFloatAtRangeEnd();
    }
    if (dictionary.expUnderflowInSolution()) {
      if (!expUnderflowWarned) {
        expUnderflowWarned = true;
        FzConsole.printlnWarningErr(
            "%% WARNING: a solution has an argument of exp (float_exp, float_ln, float_log10,"
                + " float_log2 or float_pow) where exp underflows, below -708.4, whose result is"
                + " read back; it may be no solution, and no optimality, unsatisfiability or"
                + " completeness is claimed from it");
      }
      if (costVariable == null) {
        // every solution of an enumeration counts
        dictionary.noteInexactFloatConstraint();
      } else {
        expUnderflowAtBest = true;
      }
    } else {
      // a better solution without underflow is real: the solutions it supersedes cut off only
      // solutions that are no better than it
      expUnderflowAtBest = false;
    }

    if (presolve != null) {
      presolve.returnSolution();
    }

    // the variables that table variable elimination removed get values from the others
    eliminatedValues =
        output.tableElimination == null ? Map.of() : output.tableElimination.values();
    // and those of the sums that zero-sum detection dropped from the terms
    if (output.zeroSums != null) {
      eliminatedValues = new IdentityHashMap<>(eliminatedValues);
      output.zeroSums.addValues(eliminatedValues);
    }
    // and the index variables and results of the disjunctions from the arrays
    if (output.indexDisjunctions != null) {
      eliminatedValues = new IdentityHashMap<>(eliminatedValues);
      output.indexDisjunctions.addValues(eliminatedValues);
    }

    if (distinctOutputs != null
        && !printsDistinct
        && !distinctOutputs.firstTime(eliminatedValues)) {
      // the output of an earlier solution, with other values of variables that are not printed
      return;
    }
    numberSolutions++;
    solutionFound = true;

    if (!output.outputVariables.isEmpty()) {
      appendOutputVariablesToBuffer(printBuffer);
    }

    for (int i = 0; i < output.outputArray.size(); i++) {
      printBuffer.append(output.outputArray.get(i).toString(eliminatedValues)).append("\n");
    }

    if (options.getVerbose()) {
      appendVerboseStatsToBuffer(printBuffer);
    }

    printBuffer.append("----------\n");

    Portfolio.Worker worker = options.portfolioWorker();
    if (worker != null) {
      worker.objectiveScale(dictionary.objectiveScale());
      Integer cost = costVariable instanceof IntVar c ? c.min() : null;
      worker.solution(printBuffer.toString(), cost, !minimize, sharedNames(), sharedValues());
    }

    if (options.getAll()) {
      synchronized (answerLock) {
        if (!answered) {
          IO.print(printBuffer.toString());
          appendSolutionToOutputFile(printBuffer.toString());
        }
      }
    } else {
      lastSolution = printBuffer;
    }

    if (worker == null && costVariable instanceof IntVar c && gap().solution(c.min())) {
      // the best solution is within --gap of the bound: stop, as at -n, without claiming optimality
      throw new NumberSolutionsReached();
    }
    if (options.getNumberSolutions() == numberSolutions) {
      throw new NumberSolutionsReached();
    }
  }

  private ObjectiveGap gap() {
    if (objectiveGap == null) {
      objectiveGap =
          new ObjectiveGap(
              options.gap(), !minimize, options.searchStatistics() ? IO::println : null);
      objectiveGap.scale(dictionary.objectiveScale());
    }
    return objectiveGap;
  }

  /**
   * Takes a bound proved on the cost variable: no solution better than the best one has a smaller
   * cost. A portfolio thread passes it on to the portfolio.
   *
   * @param lower the bound
   * @return true when the best solution is within --gap of the bound, so the search can stop
   */
  private boolean reportBound(long lower) {
    if (!clampedDomainsKeepOptimum()) {
      return false; // domains cut to the integer range may have cut off better solutions
    }
    Portfolio.Worker worker = options.portfolioWorker();
    if (worker != null) {
      worker.objectiveScale(dictionary.objectiveScale());
      // a bound that reaches the best solution proves it optimal only when it is a bound of the
      // model itself, not of the restarts of relax and reconstruct or on_restart
      worker.bound(lower, !minimize, relaxVars == null && dictionary.onRestart == null);
      return false;
    }
    return gap().bound(lower);
  }

  /** Whether the search stopped because the best solution came within --gap of the bound. */
  private boolean gapReached() {
    return objectiveGap != null && objectiveGap.reached();
  }

  /** The names of the model's integer variables, whose values a portfolio thread shares. */
  private String[] sharedNames() {
    if (sharedNames == null) {
      sharedNames = dictionary.variableTable.keySet().toArray(new String[0]);
      sharedVars = new IntVar[sharedNames.length];
      for (int i = 0; i < sharedNames.length; i++) {
        sharedVars[i] = dictionary.getVariable(sharedNames[i]);
      }
    }
    return sharedNames;
  }

  /** The values of the variables of {@link #sharedNames()} in the solution of the store. */
  private int[] sharedValues() {
    int[] values = new int[sharedVars.length];
    for (int i = 0; i < values.length; i++) {
      IntVar v = sharedVars[i];
      values[i] = v != null && v.singleton() ? v.value() : Portfolio.UNKNOWN;
    }
    return values;
  }

  private void appendOutputVariablesToBuffer(StringBuffer printBuffer) {
    for (int i = 0; i < output.outputVariables.size(); i++) {
      appendVariableOutput(printBuffer, output.outputVariables.get(i));
    }
  }

  // the value of the model's objective for a value of its variable, which may hold the objective
  // divided by a scale (ObjectiveScaling)
  private long objectiveValue(long value) {
    return value * dictionary.objectiveScale();
  }

  // the value a solution prints for a float variable fixed to within the precision: the middle of
  // its interval (FloatInterval.toString), not its lower bound
  private static double printedValue(FloatVar v) {
    double mean = (v.min() + v.max()) / 2;
    return Double.isInfinite(mean) ? v.min() / 2 + v.max() / 2 : mean;
  }

  private void appendCostLineToBuffer(StringBuffer printBuffer) {
    if (costVariable == null) {
      return;
    }
    if (minimize) {
      if (costVariable instanceof IntVar var1) {
        printBuffer.append(MZN_STAT_OBJECTIVE).append(objectiveValue(var1.value())).append("\n");
      } else if (costVariable instanceof FloatVar fv) {
        printBuffer.append(MZN_STAT_OBJECTIVE).append(printedValue(fv)).append("\n");
      }
    } else {
      if (costVariable instanceof IntVar var1) {
        printBuffer.append(MZN_STAT_OBJECTIVE).append(objectiveValue(-var1.value())).append("\n");
      } else if (costVariable instanceof FloatVar fv) {
        printBuffer.append(MZN_STAT_OBJECTIVE).append(-printedValue(fv)).append("\n");
      }
    }
  }

  private void appendVerboseStatsToBuffer(StringBuffer printBuffer) {
    long nodes = searchNodes();
    appendCostLineToBuffer(printBuffer);
    double cpuTime = getSearchTime_ms();
    printBuffer.append("%%%mzn-stat: nodes=").append(nf.format(nodes)).append("\n");
    if (options.searchStatistics()) {
      printBuffer
          .append("%%%mzn-stat: nodesPerSecond=")
          .append(nf.format(cpuTime == 0 ? 0.0 : (double) nodes / (cpuTime / 1000)))
          .append("\n");
    }
    // LCG search keeps the restart calculator of --restart without a restart search
    if (restartCalculator != null && rs != null) {
      printBuffer.append("%%%mzn-stat: restarts=").append(nf.format(rs.restarts())).append("\n");
    }
    printBuffer.append("%%%mzn-stat: solveTime=").append(nf.format(cpuTime / 1000)).append("\n");
    printBuffer.append("%%%mzn-stat-end\n");
  }

  int getKind(String k) {
    return switch (k) {
      case SATISFY ->
          // 0 = satisfy
          0;
      case MINIMIZE_LITERAL ->
          // 1 = minimize
          1;
      case MAXIMIZE_LITERAL ->
          // 2 = maximize
          2;
      default ->
          throw new IllegalArgumentException("Not supported search kind; compilation aborted");
    };
  }

  private IntVar getCostFromIdent(String ident) {
    IntVar cost = dictionary.getVariable(ident);
    if (cost != null) {
      return cost;
    }
    Integer costInt = dictionary.checkInt(ident);
    return costInt != null ? new IntVar(store, costInt, costInt) : null;
  }

  private IntVar getCostFromArrayAccess(String ident, int index) {
    IntVar[] a = dictionary.getVariableArray(ident);
    if (a != null) {
      return a[index];
    }
    int[] costInt = dictionary.getIntArray(ident);
    if (costInt != null && (index < 0 || index >= costInt.length)) {
      throw new IllegalArgumentException(
          "Index out of bound for " + ident + "[" + (index + 1) + "]");
    }
    if (costInt != null) {
      return new IntVar(store, costInt[index], costInt[index]);
    }
    return null;
  }

  IntVar getCost(ASTSolveExpr node) {

    if (node.getType() == 0) { // ident
      return getCostFromIdent(node.getIdent());
    }
    if (node.getType() == 1) { // array access
      return getCostFromArrayAccess(node.getIdent(), node.getIndex());
    }
    throw new IllegalArgumentException("Wrong cost function specification " + node);
  }

  FloatVar getCostFloat(ASTSolveExpr node) {
    if (node.getType() == 0) { // ident
      FloatVar cost = dictionary.getFloatVariable(node.getIdent());
      if (cost != null) {
        return cost;
      } else { // cost is constant ?
        Double costFloat = dictionary.checkFloat(node.getIdent());
        if (costFloat != null) {
          return new FloatVar(store, costFloat, costFloat);
        } else {
          return null;
        }
      }
    } else if (node.getType() == 1) { // array access
      FloatVar[] a = dictionary.getVariableFloatArray(node.getIdent());
      ObjectiveScaling.checkIndex(node, a.length);
      return a[node.getIndex()];
    } else {
      throw new IllegalArgumentException("Wrong cost function specification " + node);
    }
  }

  void pose(Constraint c) {
    store.impose(c);
    if (debug) {
      IO.println(c);
    }
  }

  /**
   * Applies LDS or Credit heuristic search exploration if configured on the search item.
   *
   * @param label the search to apply heuristic to
   * @param si the search item with exploration configuration
   * @return true if a heuristic was applied, false otherwise
   */
  boolean applyHeuristicSearch(DepthFirstSearch<T> label, SearchItem<T> si) {
    if ("lds".equals(si.exploration())) {
      lds_search(label, si.ldsValue);
      return true;
    }
    if ("credit".equals(si.exploration())) {
      credit_search(label, si.creditValue, si.bbsValue);
      return true;
    }
    return false;
  }

  void lds_search(DepthFirstSearch<T> label, int ldsValue) {

    Lds<T> lds = new Lds<>(ldsValue);
    if (label.getExitChildListener() == null) {
      label.setExitChildListener(lds);
    } else {
      label.getExitChildListener().setChildrenListeners(lds);
    }
  }

  void credit_search(DepthFirstSearch<T> label, int creditValue, int bbsValue) {

    int maxDepth = 1000;
    CreditCalculator<T> credit = new CreditCalculator<>(creditValue, bbsValue, maxDepth);

    // the calculator counts the depth from every consistency call: it goes first and passes them
    // on to the listeners already there, such as the fail statistics of -debug
    if (label.getConsistencyListener() != null) {
      credit.setChildrenListeners(label.getConsistencyListener());
    }
    label.setConsistencyListener(credit);

    if (label.getExitChildListener() != null) {
      credit.setChildrenListeners(label.getExitChildListener());
    }
    label.setExitChildListener(credit);
    if (label.getTimeOutListener() != null) {
      credit.setChildrenListeners(label.getTimeOutListener());
    }
    label.setTimeOutListener(credit);
    // a sub-search of a sequence or a search under restarts labels again: each labeling starts
    // from the root
    if (label.getExitListener() != null) {
      credit.setChildrenListeners(label.getExitListener());
    }
    label.setExitListener(credit);
  }

  @SuppressWarnings("unchecked")
  void printSearch(DepthFirstSearch<T> s) {

    do {

      IO.print(s);

      // find next search
      if (s.childSearches == null) {
        s = null;
      } else {
        s = (DepthFirstSearch<T>) s.childSearches[0];
        IO.print(", ");
      }
    } while (s != null);
    IO.println();
  }

  public SearchItem<T> getSearch() {
    return si;
  }

  public int getSolveKind() {
    return solveKind;
  }

  /**
   * Makes the run print no answer and no solution from now on: the portfolio this thread belongs to
   * has returned.
   */
  void closeAnswer() {
    synchronized (answerLock) {
      answered = true;
    }
  }

  /**
   * Prints the answer of the run (the kept solution, the status and the statistics) unless it was
   * printed already: the shutdown hook of a run with -s prints it while the search still runs, and
   * the search must then not print a second answer after it.
   *
   * @param print what prints the answer
   * @return true if it printed the answer now
   */
  boolean printAnswer(Runnable print) {
    synchronized (answerLock) {
      if (answered) {
        return false;
      }
      answered = true;
      print.run();
      return true;
    }
  }

  void helperSolutionPrinter(String lastSolution) {

    IO.print(lastSolution);

    if (!options.getOutputFilename().isEmpty() && !lastSolution.isEmpty()) {
      try {
        IO.println("%%Output filename " + options.getOutputFilename());
        Files.writeString(
            Path.of(options.getOutputFilename()),
            lastSolution,
            StandardOpenOption.CREATE,
            StandardOpenOption.TRUNCATE_EXISTING);
      } catch (IOException e) {
        log.error("Failed to write solution to {}", options.getOutputFilename(), e);
      }
    }
  }

  /** With option -a every solution goes to the output file; the first one truncates it. */
  private void appendSolutionToOutputFile(String solution) {
    if (options.getOutputFilename().isEmpty()) {
      return;
    }
    try {
      Files.writeString(
          Path.of(options.getOutputFilename()),
          solution,
          StandardOpenOption.CREATE,
          numberSolutions == 1 ? StandardOpenOption.TRUNCATE_EXISTING : StandardOpenOption.APPEND);
    } catch (IOException e) {
      log.error("Failed to write solution to {}", options.getOutputFilename(), e);
    }
  }

  /** Starts the CPU timer for measuring search time. */
  void startTimer() {

    if ("true".equals(P)) {
      timer = new SystemTimer();
    } else {
      timer = new ThreadTimer();
    }

    startCpu = timer.getCpuTime();
  }

  /** Sets floating point precision for the store. */
  public static class PrecisionSetting implements InitializeListener {

    final double precision;
    InitializeListener[] initializeChildListeners;
    // the precision in force when the search started
    double previous = FloatDomain.precision();

    /**
     * Constructs precision setting with the specified precision value.
     *
     * @param p the precision value
     */
    PrecisionSetting(double p) {
      precision = p;
    }

    /** {@inheritDoc} */
    public void executedAtInitialize(Store store) {
      previous = FloatDomain.precision();
      FloatDomain.setPrecision(precision);
    }

    /** {@inheritDoc} */
    public void setChildrenListeners(InitializeListener[] children) {
      initializeChildListeners = new InitializeListener[children.length];
      System.arraycopy(children, 0, initializeChildListeners, 0, children.length);
    }

    /** {@inheritDoc} */
    public void setChildrenListeners(InitializeListener child) {
      initializeChildListeners = new InitializeListener[1];
      initializeChildListeners[0] = child;
    }
  }

  /**
   * Gives back, when a float search ends, the precision of the float search it runs under. A float
   * search sets its precision when it starts, and a child search of another precision left that one
   * in force after it returned: the master search, whose variables are split only down to its own
   * precision, found them no longer singleton when it recorded its solution and threw "Variable is
   * not grounded in the solution" (seq_search of float_search 0.01 then 0.0001).
   */
  static final class PrecisionRestore implements ExitListener {

    private final DepthFirstSearch<?> label;

    PrecisionRestore(DepthFirstSearch<?> label) {
      this.label = label;
    }

    /** {@inheritDoc} */
    public void executedAtExit(Store store, int solutionsNo) {
      for (Search<? extends Var> s = label.masterSearch; s != null; ) {
        if (s instanceof PrioritySearch<?>) {
          // a sub-search of a priority search runs below a node of another sub-search, not of its
          // master: the precision in force when it started is that of the search it runs under
          if (label.getInitializeListener() instanceof PrecisionSetting own) {
            FloatDomain.setPrecision(own.previous);
          }
          return;
        }
        if (!(s instanceof DepthFirstSearch<?> master)) {
          return;
        }
        if (master.getInitializeListener() instanceof PrecisionSetting setting) {
          FloatDomain.setPrecision(setting.precision);
          return;
        }
        s = master.masterSearch;
      }
    }

    /** {@inheritDoc} */
    public void setChildrenListeners(ExitListener[] children) {
      // no children
    }

    /** {@inheritDoc} */
    public void setChildrenListeners(ExitListener child) {
      // no children
    }
  }

  /**
   * The solution listener of a priority search over float searches of different precisions: it
   * records a solution at the coarsest of them, down to which every float variable of the search
   * has been split.
   */
  static final class CoarsePrecisionRecord<T extends Var> extends SimpleSolutionListener<T> {

    private final double precision;

    CoarsePrecisionRecord(double precision) {
      this.precision = precision;
    }

    /** {@inheritDoc} */
    @Override
    public boolean executeAfterSolution(Search<T> search, SelectChoicePoint<T> select) {
      double current = FloatDomain.precision();
      FloatDomain.setPrecision(Math.max(current, precision));
      try {
        return super.executeAfterSolution(search, select);
      } finally {
        FloatDomain.setPrecision(current);
      }
    }
  }

  /** Listener that tracks cost during solve. */
  public class CostListener<T extends Var> extends SimpleSolutionListener<T> {

    /** {@inheritDoc} */
    public boolean executeAfterSolution(Search<T> search, SelectChoicePoint<T> select) {

      boolean returnCode = super.executeAfterSolution(search, select);

      finalNumberSolutions++;

      printSolution();

      return returnCode;
    }
  }
}
