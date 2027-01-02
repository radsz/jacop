/*
 * LcgSolver.java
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

import java.io.IOException;
import java.io.OutputStream;
import java.io.UncheckedIOException;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.SplittableRandom;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.IntSupplier;
import java.util.function.LongConsumer;
import org.jacop.api.SatisfiedPresent;
import org.jacop.constraints.AbstractReifiedConstraint;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.ChannelOrder;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.ConditionalSelect;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Count;
import org.jacop.constraints.ImpliesNot;
import org.jacop.constraints.IncreasingSum;
import org.jacop.constraints.LinearForms;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.binpacking.Binpacking;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.knapsack.Knapsack;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.regular.LayeredGraphConstraint;
import org.jacop.constraints.table.HybridTable;
import org.jacop.core.AffineView;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.RucopTrace;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.jasat.cdcl.ExternalPropagator;
import org.jacop.jasat.cdcl.VarHeap;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.ClauseMiner;
import org.jacop.lcg.ClauseModel;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.ExplanationChecker;
import org.jacop.lcg.ExplanationMinimality;
import org.jacop.lcg.ImpliedClauses;
import org.jacop.lcg.LinearExplainable;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.Mirrored;
import org.jacop.lcg.MirroredChoice;
import org.jacop.lcg.PbModel;
import org.jacop.search.Impacts;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.free.SharedSolution;
import org.jacop.search.lns.AdaptiveLns;

/**
 * Lazy clause generation with JaSAT: the constraints of a store propagate as an external propagator
 * of {@link CdclSolver}, whose conflict analysis learns from their explanations.
 *
 * <p>The atoms of the store's {@link AtomicTrail} are the solver's literals {@code [x >= v]} and
 * {@code [x = v]}, created lazily when an atom, a reason or a decision first needs one. Each new
 * {@code [x >= v]} is linked by clauses to the nearest ones of its variable and each {@code [x =
 * v]} to {@code [x >= v]} and {@code [x >= v + 1]}. The store level follows the solver's decision
 * level. When the solver assigns literals they are applied to the domains and the store propagates;
 * every atom it records goes back to the solver with its explanation as reason, and a failure
 * becomes a conflict clause of the explanations. When every literal is assigned and a variable is
 * not fixed, the solver branches on {@code [x <= min]} of the unfixed variable with the smallest
 * domain.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class LcgSolver implements ExternalPropagator {

  // the value of a system property that turns an option off
  private static final String FALSE = "false";

  /** The start of a clause step of the proof, before its first literal. */
  private static final String RUP_ONE = "rup 1 ";

  /** The end of a clause step of the proof. */
  private static final String CLAUSE_END = " >= 1 ;\n";

  private static final int GE_KIND = 0;
  private static final int EQ_KIND = 1;

  private final Store store;
  private final CdclSolver sat = new CdclSolver();
  private final AtomicTrail trail;
  private final int baseLevel;
  private boolean rootFailed;

  /**
   * Whether the property {@code jacop.lcg.fullFixpoint} is set; it then decides {@link
   * #setFullFixpoint} for every model.
   */
  public static final boolean FULL_FIXPOINT_SET =
      System.getProperty("jacop.lcg.fullFixpoint") != null;

  /**
   * Runs the store to its fixpoint before clauses propagate again; false returns to the clauses
   * after each pruning.
   */
  private boolean fullFixpoint =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.fullFixpoint", "true"));

  // per variable (by trail id): the root domain and the literals created so far (value -> variable)
  private IntVar[] vars = new IntVar[0];
  private IntDomain[] root = new IntDomain[0];
  // whether the root domain of a variable has values other than 0 and 1, read at every bump
  private boolean[] wideRoot = new boolean[0];
  // the bounds of the root domains, read for every atom's literal
  private int[] rootMin = new int[0];
  private int[] rootMax = new int[0];
  private final LiteralMap[] ge;
  private final LiteralMap[] eq;
  // the literals of ge linked to their neighbours by binary clauses; the others are transient
  private final LiteralMap[] linked;

  /**
   * Releases the literals created only to push a bound, as in Chuffed's lazy literals with the
   * unused ones collected: such a literal is in no clause, and when the level it was created at is
   * backtracked, its variable is given to the next new literal. The literals of a variable then
   * stay few, so a bound change no longer runs down a long chain of binary clauses.
   */
  private static final boolean RELEASE =
      !FALSE.equals(System.getProperty("jacop.lcg.releaseLiterals"));

  // per DIMACS variable: true while a transient literal, in no clause and not linked
  private boolean[] transientLit = new boolean[16];
  // per DIMACS variable: a kept [x = v] not linked to the bounds (see keep)
  private boolean[] unlinkedEq = new boolean[16];
  private int[] unlinked = new int[16];
  private int numUnlinked;
  // per DIMACS variable: a transient [x = v] made for a decision, which short reasons do not keep
  private boolean[] decisionEq = new boolean[16];
  // the transient literals by the decision level they were created at
  private int[] transients = new int[64];
  private int[] transientLevel = new int[64];
  private int numTransients;
  // released DIMACS variables, given to the next new literals
  private int[] free = new int[16];
  private int numFree;
  // linked literals the domains imply, with the entries that imply them, pushed first
  private int[] impliedLits = new int[16];
  private int[] impliedEntries = new int[16];
  private int numImplied;

  /** Statistics: transient literals released. */
  public long literalsReleased;

  /**
   * The solver variables in use above which a value removal with no literal of its own is kept out
   * of the solver: a clause that would cite it cites its explanation instead. Each solver variable
   * costs a few hundred bytes, and an alldiff over 4096 variables of 4096 values removes 8.4
   * million values on one branch, more than a 3 GB heap holds. The system property {@code
   * jacop.lcg.literalBudget} sets it; by default one variable per 1 KB of the maximum heap.
   */
  private long literalBudget =
      Long.getLong("jacop.lcg.literalBudget", Runtime.getRuntime().maxMemory() / 1024);

  /** Statistics: value removals kept out of the solver (see {@link #literalBudget}). */
  public long deferredAtoms;

  private final EntryList scratchEntries = new EntryList();

  /** Statistics: literals [x >= v] linked to their neighbours. */
  public long boundLiterals;

  /** Statistics: literals [x = v]. */
  public long equalityLiterals;

  /** Statistics: transient literals, created to push an atom and released unless kept. */
  public long transientLiterals;

  /** Statistics: solver variables that are not atoms, such as outputs of encodings. */
  public long auxiliaryVariables;

  // per DIMACS variable: its variable's trail id, kind and value
  private int[] litVar = new int[16];
  private byte[] litKind = new byte[16];
  private int[] litValue = new int[16];
  // semantic minimisation: learnt literals sorted by variable, and those removed
  private long[] minimizeKeys = new long[16];
  private boolean[] minimizeRemoved = new boolean[16];

  // clauses linking new literals, added through externalClause
  private final ArrayDeque<int[]> structural = new ArrayDeque<>();

  // SAT assignments not yet applied to the domains
  private int[] pending = new int[64];
  private int numPending;

  // per trail entry recorded while applying a solver literal: that literal
  private int[] cause = new int[64];

  private int pushed; // trail entries below are true in the solver
  private boolean failed;
  private int[] pushedReason;
  // buffers of conflict and reason: the atoms to explain, those in the solver, other literals,
  // and stamps of the entries explained and of the clause's literals (by 2 * variable + sign)
  private final EntryList failureAtoms = new EntryList();
  private final EntryList conflictInSolver = new EntryList();
  private final EntryList conflictLits = new EntryList();
  private final EntryList reasonEntries = new EntryList();
  private int[] entryStamp = new int[64];
  // the slack of each entry in the current conflict, valid where entryStamp has its stamp
  private int[] entrySlack = new int[64];
  private int[] litStamp = new int[64];
  private int stamp;
  private int[] propagated = new int[16]; // per DIMACS variable pushed as an atom: its entry
  private int[] solution;
  private Runnable onSolution;
  // run after a solution of the enumeration is blocked (see onBlocked)
  private Runnable onBlocked;
  // the variables whose values each solution of a satisfaction search excludes, so that the search
  // goes on to the next solution (see setEnumeration); null: the search stops at the first one
  private int[] enumerated;
  // takes the objective's bound at the root each time minimize leaves the root with a better one
  private LongConsumer onBound;
  private long lastBound = Long.MIN_VALUE;
  private ExplanationChecker checker;
  private final Map<String, long[]> explanationCounts = new TreeMap<>();

  // every this many explanations one is minimised (see ExplanationChecker#minimise), 0 for none
  private final int minimality = Integer.getInteger("jacop.lcg.minimality", 0);
  private ExplanationMinimality minimiser;
  private long untilMinimised;
  private final Map<String, long[]> minimalityCounts = new TreeMap<>();

  // cut-based conflict analysis of linear failures (LinearConflict): "stats" only counts what it
  // derives, "learn" also imposes each learnt sum at the root, the next time the search is there
  private final String linearMode = System.getProperty("jacop.lcg.linear", "off");
  private LinearConflict linear;
  private final List<LinearForm> learntLinear = new ArrayList<>();
  private final Set<LinearForm> learntSeen = new HashSet<>();
  private final int linearLimit = Integer.getInteger("jacop.lcg.linearLimit", 20_000);

  /** Learnt linear sums imposed. */
  public long linearImposed;

  /** Statistics: reasons the solver asked for. */
  public long reasons;

  /** Statistics: literals of those reasons. */
  public long reasonLiterals;

  /** Statistics: solutions found by {@link #minimize}. */
  public long solutions;

  /** Statistics: atoms propagated to the solver. */
  public long atomsPropagated;

  /** Statistics: reason literals replaced by a weaker literal the solver already has. */
  public long liftedLiterals;

  // cite a weaker existing literal for a lifted bound, unless -Djacop.lcg.liftLiterals=false
  private final boolean liftLiterals = !FALSE.equals(System.getProperty("jacop.lcg.liftLiterals"));

  /** Statistics: distinct literals pushed as atoms. */
  public long atomLiterals;

  /** Statistics: distinct literals pushed as atoms that occur in a learnt clause. */
  public long atomLiteralsLearnt;

  // per DIMACS variable: 1 once pushed as an atom, 2 once it also occurred in a learnt clause
  private byte[] atomUse = new byte[16];

  /** Statistics: failures of the constraints turned into conflict clauses. */
  public long constraintConflicts;

  /**
   * Statistics: decisions made on integer variables, by activity or when every literal was
   * assigned.
   */
  public long searchDecisions;

  /** Statistics: activity decisions on late variables (see {@link #setLateVariables}). */
  public long lateDecisions;

  /**
   * Statistics: the changes of order of activity branching before the first solution (see {@link
   * #setBooleansFirstTurnsUntilSolution}).
   */
  public long booleansFirstTurnsBeforeSolution;

  /** Statistics: the late variables (see {@link #setLateVariables}). */
  public long lateVariables;

  /** Statistics: the unfixed 0/1 variables at the start, late ones included. */
  public long booleanVariables;

  /** Statistics: the unfixed variables at the start that are not 0/1, late ones included. */
  public long wideVariables;

  /** Statistics: decisions taken from the model's search annotation. */
  public long annotationDecisions;

  // the selection that starts the activity runs of fixed search with restarts, or null
  private SelectChoicePoint<? extends Var> activityGuide;

  /** Statistics: decisions taken from the selection that starts the activity runs. */
  public long guideDecisions;

  /** How decisions are made outside the runs of the search annotation. */
  public enum Branching {
    /** On the most active integer variable, by the activity of its literals in learnt clauses. */
    ACTIVITY,
    /** The SAT solver's own decisions on literals, by their activity and saved phases. */
    LITERALS,
    /**
     * As LITERALS, but as ACTIVITY from {@link #AUTO_CONFLICTS} conflicts to the first solution.
     */
    AUTO,
    /**
     * Runs take turns at each restart: with an annotation under free search, the annotation
     * (completed by ACTIVITY), then LITERALS, then ACTIVITY; without one, LITERALS and ACTIVITY.
     */
    ALTERNATE
  }

  /** Restarts under fixed search: how the runs between restarts branch. */
  public enum FixedRestarts {
    /** No restarts: the annotation is followed down each branch, as without learning. */
    OFF,
    /** Every run follows the annotation from its first variable, with the learnt clauses kept. */
    REPLAY,
    /** Runs take turns at each restart: the annotation, then activity branching. */
    ALTERNATE,
    /**
     * Runs take turns at each restart: the annotation, the SAT solver's own decisions on literals,
     * then activity branching, as {@link Branching#ALTERNATE} does under free search.
     */
    TURNS
  }

  /** Conflicts without a solution after which {@link Branching#AUTO} uses activity branching. */
  public static final long AUTO_CONFLICTS = 1000;

  private Branching branching =
      Branching.valueOf(
          System.getProperty("jacop.lcg.branching", "activity").toUpperCase(Locale.ROOT));
  // whether decisions are on the most active variable, now
  private boolean activityBranching = branching == Branching.ACTIVITY;
  private long runs; // restarts so far, for the turns of Branching.ALTERNATE
  // whether a run that improved the best solution keeps its turn at the next restart
  private boolean keepImprovingRun;
  private boolean improvedInRun;
  private final String valueChoice = System.getProperty("jacop.lcg.value", "split");
  // last-conflict branching, on unless -Djacop.lcg.lastConflict=false
  private final boolean lastConflict = !FALSE.equals(System.getProperty("jacop.lcg.lastConflict"));
  private int decisionVar = -1; // the variable of the last activity decision
  private int conflictVar = -1; // the variable to branch on next, after a conflict
  private long backtrackConflicts;
  // semantic minimisation of learnt clauses, on unless -Djacop.lcg.semantic=false
  private final boolean semantic = !FALSE.equals(System.getProperty("jacop.lcg.semantic"));
  // semantic UIPs in conflict analysis, on unless -Djacop.lcg.semanticUip=false
  private final boolean semanticUip = !FALSE.equals(System.getProperty("jacop.lcg.semanticUip"));
  private final double[] activity;
  // the variables by activity; with Booleans first only the 0/1 ones, the others in wide, which
  // is branched on only once every 0/1 variable is fixed, as in CP-SAT's default search
  private final VarHeap heap = new VarHeap();
  private final VarHeap wide = new VarHeap();
  // Booleans first unless -Djacop.lcg.booleansFirst=false, which keeps every variable in heap
  private boolean split = !FALSE.equals(System.getProperty("jacop.lcg.booleansFirst"));
  // a lazy activity order under fixed search, see VarHeap.setLazy
  private static final boolean LAZY_ORDER =
      !FALSE.equals(System.getProperty("jacop.lcg.lazyOrder"));
  // whether the runs of activity branching take turns with and without Booleans first
  private boolean booleansFirstTurns;
  // whether the runs of activity branching take those turns only until the first solution, then
  // keep the order set before solving
  private boolean booleansFirstTurnsUntilSolution;
  private long booleansFirstTurnsAfter;
  private boolean splitAtStart;
  // variables branched on only when every variable of heap and wide is fixed (defined variables)
  private final VarHeap lateHeap = new VarHeap();
  private final boolean[] late;
  // variables that no constraint uses: never branched on, at their least value in a solution
  private final boolean[] unused;
  private double activityInc = 1;
  // per integer variable: the conflict count at its last bump
  private long[] bumpedAt = new long[0];
  private long activityConflicts;
  // variables taken off the heap because they were fixed, with the decision level at the time
  private int[] popped = new int[16];
  private int[] poppedLevel = new int[16];
  private int numPopped;
  // the values of the last solution, preferred in decisions
  private int[] phase;
  // target phases of activity branching (CaDiCaL's target phases over integer values): the values
  // of the variables fixed at the conflict with the longest SAT trail since the last restart, taken
  // until the first solution gives its values. On under free search (-f) by default;
  // -Djacop.lcg.targetPhase=true|false turns it on or off in every mode.
  static final String TARGET_PHASE = System.getProperty("jacop.lcg.targetPhase");
  private int[] targetValue;
  private boolean[] targetSet;
  private int targetTrail;

  /** Statistics: snapshots of target phases (see {@code jacop.lcg.targetPhase}). */
  public long targetSnapshots;

  /** Statistics: activity decisions that took a target phase's value. */
  public long targetDecisions;

  // the model's search annotation: used in every run, or in every other run when free
  private SelectChoicePoint<? extends Var> annotation;
  private boolean freeSearch;
  // the annotation's index (see SelectChoicePoint#getIndex) after its decisions, with the decision
  // level each was taken at: its variables before the index are fixed while that level stands, so
  // the next decision starts there instead of scanning the fixed variables again. ANNOTATION_DONE
  // marks a level where it had fixed all its variables
  private int[] annotationIndex = new int[16];
  private int[] annotationLevel = new int[16];
  private int numAnnotationIndices;
  private static final int ANNOTATION_DONE = -1;
  private boolean annotationRun;
  // the backjump length above which the runs of the annotation backtrack one level instead, see
  // setAnnotationChrono; negative: never
  private int annotationChrono = -1;
  // restarts under fixed search, see setFixedRestarts
  private FixedRestarts fixedRestarts = FixedRestarts.OFF;
  // restarts wait for the first solution
  private boolean restartsAfterSolution;

  private double lowerBoundShare;
  private long lowerBoundBudget;

  /** Statistics: runs of objective lower-bound search. */
  public long lowerBoundRuns;

  /** Statistics: lower-bound runs that raised the lower bound. */
  public long lowerBoundRaised;

  // objective shaving: a lower-bound run assumes the objective at most its lower bound plus this
  // step minus one; the step doubles when the run proves that impossible and halves when the run
  // runs out of conflicts. 0 turns shaving off: each run assumes the lower bound itself
  private long shaveStep;
  private boolean shaving;
  // the factor by which the lower-bound runs' share grows after a round without a better solution
  private double shaveGrowth = 1;

  // dichotomic bound search: the relative gap below which it gives way to branch and bound; 0 = off
  private double bisectGap;

  // -Djacop.lcg.bisectUncored=false: an objective that the core-guided phase cannot take (no
  // linear sum, such as the index of an element, a maximum or a product) keeps branch and bound
  // with lower-bound runs instead of dichotomic probes of its bound
  private static final boolean BISECT_UNCORED =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.bisectUncored", Boolean.TRUE.toString()));

  // -Djacop.lcg.bisectUncoredAfter: the conflicts of branch and bound with lower-bound runs before
  // such an objective goes to bisection; easy models end before it
  private long bisectUncoredAfter = Long.getLong("jacop.lcg.bisectUncoredAfter", 100_000L);

  // the bisection runs for an objective the core-guided phase cannot take, until the bound meets
  // the best solution
  private boolean uncoredBisection;

  // the conflict count at which branch and bound with lower-bound runs gives way to bisection, for
  // an objective the core-guided phase cannot take; Long.MAX_VALUE = never
  private long uncoredSwitch = Long.MAX_VALUE;

  /** Statistics: probes of dichotomic bound search. */
  public long bisectProbes;

  /** Statistics: solutions found elsewhere whose values activity branching took up. */
  public long sharedPhases;

  /** Statistics: probes of dichotomic bound search that proved their half empty. */
  public long bisectRaised;

  /** Statistics: probes of dichotomic bound search that ran out of conflicts. */
  public long bisectLimits;

  // the variable minimised by branch and bound, or -1
  private int objective = -1;
  private int[] best;
  // after the core phase, branch and bound starts from the activity before it, unless
  // -Djacop.lcg.coreRestore=false
  private static final boolean CORE_RESTORE =
      !FALSE.equals(System.getProperty("jacop.lcg.coreRestore"));
  // the core phase gives its time to branch and bound when it has no solution of its own by this
  // share of
  // its time; 0 turns it off. With the restore it scored 21.3 against 14.7 and 24.3 against 12.7 on
  // the Challenge sample in two pairings, and 21.8 against 22.2 and 22.9 against 21.1 on the
  // OR-Tools set; either alone lost.
  private static final double CORE_NO_SOLUTION =
      Double.parseDouble(System.getProperty("jacop.lcg.coreNoSolution", "0.33"));
  private double coreShare;
  private long coreBudget;
  private long coreCallLimit;
  private double coreDelayShare;
  private long coreDelayBudget;
  private double coreProbeShare;
  // the core-guided phase runs only without a solution of the branch and bound before it
  private boolean coresWithoutSolutionOnly;
  private boolean coreMode; // solutions under assumptions end the search instead of bounding it
  // the run's time limit in milliseconds as given, 0 for none: the core-guided phase and the branch
  // and bound before it take their shares of its work (see WORK_PER_MS), not of the clock
  private long timeLimitMillis;
  // the work (CdclSolver#work) at which the core-guided schedule counts the run as over
  private long workEnd = Long.MAX_VALUE;
  private CoreSearch coreSearch;
  // the conflict limit set before minimize, which its phases keep
  private long conflictCap = Long.MAX_VALUE;
  // the objective value of the best solution found outside this solver, and the last one imported
  private IntSupplier sharedBound;
  private int importedBound = Integer.MAX_VALUE;

  // the best solution found elsewhere, whose values activity branching takes up with its bound
  private SharedSolution sharedPhase;
  // a shared bound at or below the objective's smallest value: no better solution exists
  private boolean sharedBoundUnreachable;

  private AdaptiveLns lns;
  private double lnsShare;

  // neighbourhood runs pause while no better solution has come for lnsStall times the time from the
  // start of minimize to the last better one, and at least lnsStallMin nanoseconds; 0 never pauses
  private double lnsStall;
  private long lnsStallMin;
  private long minimizeStart;
  private long lastImprovement;

  /** The rounds of {@link #minimize} that skipped their neighbourhood runs as stalled. */
  public long lnsStallSkips;

  private long lnsConflicts;
  private int[] lnsIds;

  /** Runs in large neighbourhoods. */
  public long lnsRuns;

  /** Runs in large neighbourhoods that improved the best solution. */
  public long lnsImproved;

  // clauses shared with solvers of the same model in other threads (null: none)
  private SharedClauses shared;
  private int sharedSource;
  // per variable its number in the shared clauses (-1: not shared), and the reverse
  private int[] sharedId;
  private int[] sharedLocal;
  // the search tree divided with other solvers (search splitting), or null
  private SharedTree tree;
  // per variable its number in the tree's cubes (-1: no split on it), and the reverse; also the
  // elements of arrays of variables, which clause sharing leaves out
  private int[] treeId;
  private int[] treeLocal;
  // the cube this solver solves under, and the atom it keeps after a split it asked for
  private int[] cube;
  private int[] splitAtom;
  private volatile boolean stopRequested;

  /** Statistics: cubes of the shared tree this solver took, gave away by splits, and closed. */
  public long treeCubes;

  /** Statistics: the cubes this solver gave away by splitting its own. */
  public long treeSplits;

  /** Statistics: the cubes this solver closed. */
  public long treeClosed;

  // the root bounds last published
  private int[] publishedMin;
  private int[] publishedMax;
  private int sharedRead;
  private final List<int[]> exportBatch = new ArrayList<>();
  private final ArrayDeque<int[]> imports = new ArrayDeque<>();

  /** Learnt clauses given to the solvers of other threads. */
  public long clausesExported;

  /** Root bounds given to the solvers of other threads, as unit clauses. */
  public long boundsExported;

  /** Clauses of other threads' solvers added to this one. */
  public long clausesImported;

  /** Clauses of other threads' solvers left out: satisfied at the root or on missing literals. */
  public long clausesSkipped;

  /**
   * Builds the solver for the constraints imposed in a store. The store is propagated first; its
   * domains then are the root facts.
   *
   * @param store the store with its variables and constraints
   * @throws IllegalArgumentException if the store has an affine view: its atoms would be those of a
   *     variable of its own, while its domain is the base's, so the reasons over two views of one
   *     base are wrong. Also if a variable with constraints is neither an integer variable nor
   *     mirrored by integer variables (a float variable, or a set variable without {@code
   *     SetMirror}): the solver has no atoms for its domain, so the reasons over the integer
   *     variables alone are not implied.
   */
  public LcgSolver(Store store) {
    for (int i = 0; i < store.size(); i++) {
      Var v = store.vars[i];
      if (v instanceof AffineView view) {
        throw new IllegalArgumentException(
            "LcgSolver does not support affine views such as " + view.id());
      }
      if (!(v instanceof IntVar)
          && !(v instanceof Mirrored m && m.mirror() != null)
          && !v.singleton()
          && v.sizeConstraints() > 0) {
        throw new IllegalArgumentException(
            "LcgSolver supports only integer variables and mirrored set variables, not " + v.id());
      }
    }
    this.store = store;
    rootFailed = !store.consistency();
    if (rootFailed) {
      failedAtRoot = store.recentlyFailedConstraint;
    }
    this.baseLevel = store.level; // consistency may raise the level after impositions
    trail = new AtomicTrail(store);
    if (liftLiterals) {
      trail.setWeakerBounds(this::weakest);
    }
    // reasons of up to three literals stay as clauses; with the full fixpoint this scored 22.8
    // against 20.2 on the OR-Tools set and 18.9 against 19.1 on the Challenge sample, and proved
    // one more instance in each
    sat.setExternalReasonKeep(Integer.getInteger("jacop.lcg.reasonKeep", 3));
    sat.setExternalWork(() -> WORK_PER_CALL * store.numberConsistencyCalls);
    applyShrink(false);
    // learnt clauses keep longer in LCG, where a level holds many atoms: core up to LBD 3, middle
    // up to 8 scored 19.4 against 15.6 for 2 and 6 on the Challenge sample, in four pairings
    sat.setTierLimits(3, 8);
    // activity bumps every variable the conflict analysis met, not only the learnt clause's
    // (MiniSat): 600 s wide set, default mode 22 better / 9 worse, -f 19 / 14
    sat.setAnalysedNotify(!"learnt".equals(System.getProperty("jacop.lcg.bump", "seen")));
    // after the first 1,000 conflicts in focused mode, stable mode for good: restarts are far
    // rarer, and each costs the CP propagation back down. Under --lcg -f, on the 123 mznbench
    // instances with at least 2,000 conflicts in 60 s, 23 better and 13 worse, 59 against 54 runs
    // complete (three builds side by side); the other 126 instances barely reach stable mode
    sat.setStableForGood(
        Boolean.parseBoolean(System.getProperty("jacop.lcg.stableForGood", "true")));
    if (Boolean.getBoolean("jacop.lcg.check")) {
      checker = new ExplanationChecker(trail);
    }
    if (minimality > 0) {
      minimiser = new ExplanationMinimality(trail);
    }
    if (!"off".equals(linearMode)) {
      linear =
          new LinearConflict(
              trail,
              store,
              e -> e < cause.length && cause[e] != 0 ? sat.reasonKind(cause[e]) : 6,
              Boolean.parseBoolean(System.getProperty("jacop.lcg.linearKept", "true"))
                  ? this::linearOrigin
                  : null);
    }
    List<IntVar> all = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof IntVar x) {
        all.add(x);
      }
    }
    for (Var v : store.namedVariables()) {
      if (v instanceof BooleanVar b) {
        all.add(b);
      }
    }
    int n = 0;
    for (IntVar x : all) {
      n = Math.max(n, trail.id(x) + 1);
    }
    vars = new IntVar[n];
    root = new IntDomain[n];
    ge = new LiteralMap[n];
    eq = new LiteralMap[n];
    linked = new LiteralMap[n];
    activity = new double[n];
    bumpedAt = new long[n];
    Arrays.fill(bumpedAt, -1);
    heap.grow(n, activity);
    wide.grow(n, activity);
    lateHeap.grow(n, activity);
    late = new boolean[n];
    unused = new boolean[n];
    wideRoot = new boolean[n];
    rootMin = new int[n];
    rootMax = new int[n];
    for (IntVar x : all) {
      int i = trail.id(x);
      vars[i] = x;
      // the trail took the same root domain when it was made: one copy per variable, not two
      IntDomain atTrail = trail.rootDomain(x);
      root[i] = atTrail.eq(x.dom()) ? atTrail : x.dom().cloneLight();
      rootMin[i] = root[i].min();
      rootMax[i] = root[i].max();
      wideRoot[i] = rootMin[i] < 0 || rootMax[i] > 1;
      ge[i] = LiteralMap.NO_LITERALS;
      eq[i] = LiteralMap.NO_LITERALS;
      linked[i] = LiteralMap.NO_LITERALS;
      if (!root[i].singleton()) {
        heapOf(i).insert(i);
        if (rootMin[i] < 0 || rootMax[i] > 1) {
          wideVariables++;
        } else {
          booleanVariables++;
        }
      }
    }
    sat.connect(this);
    String mineFile = System.getProperty("jacop.lcg.mine");
    if (mineFile != null) {
      miner = new ClauseMiner(trail, store, mineFile);
      sat.setLearntExport(miner.maxSize, Integer.MAX_VALUE);
    }
  }

  // research tool: classifies learnt clauses by the constraints that imply them, or null
  private ClauseMiner miner;

  private void mine(int[] clause) {
    IntVar[] x = new IntVar[clause.length];
    int[] kind = new int[clause.length];
    int[] value = new int[clause.length];
    boolean[] positive = new boolean[clause.length];
    for (int k = 0; k < clause.length; k++) {
      int d = Math.abs(clause[k]);
      int i = d < litVar.length ? litVar[d] : -1;
      if (i < 0 || vars[i] == null) {
        miner.auxiliary();
        return;
      }
      x[k] = vars[i];
      kind[k] = litKind[d] == EQ_KIND ? ClauseMiner.EQ : ClauseMiner.GE;
      value[k] = litValue[d];
      positive[k] = clause[k] > 0;
    }
    miner.learnt(x, kind, value, positive);
  }

  // --------------------------------------------------------------------------------- proof

  // the VeriPB proof and where its OPB model goes, or null
  private VeriPbProof proof;
  private OutputStream proofModel;
  private boolean proofStarted;

  // the trail of the propagation before the solver, whose changes the proof derives, or null
  private AtomicTrail rootTrail;
  // the constraint whose propagation failed at the root, and whether the proof derived the failure
  private Constraint failedAtRoot;
  private boolean rootRefuted;
  // a clause added before the search is false at the root: unit propagation over the model and the
  // root units refutes it
  private boolean clauseFailedAtRoot;
  // the trail and the domains the proof steps read: the solver's trail and its root domains, and
  // while the root propagation is logged, the root trail and the domains it has reached
  private AtomicTrail proofTrail;
  private IntDomain[] proofDomains;
  // the lines of the cardinality constraints of the proof model
  private Map<Constraint, OpbEncoder.CardinalityLines> proofCardinality = Map.of();
  // the equalities of the proof model, the first order line of each variable and the domains the
  // model states, for the core-guided phase's lower-bound line
  private Map<Constraint, OpbEncoder.EqualityLine> proofEqualities = Map.of();
  private Map<Constraint, List<OpbEncoder.EqualityLine>> proofAllEqualities = Map.of();
  // the position literals of the circuits of the proof model
  private Map<Constraint, OpbEncoder.CircuitLines> proofCircuits = Map.of();
  private Map<Constraint, OpbEncoder.TimetableLines> proofTimetables = Map.of();
  // the lines of the linear relations of the proof model, which the steps of the linear
  // relaxation combine, and the ids of those steps not deleted yet
  private Map<Constraint, long[]> proofLinearLines = Map.of();
  private final List<Long> proofLpSteps = new ArrayList<>();
  private long[] proofChains;
  private IntDomain[] proofModelDomains;
  // the auxiliary variables the proof defines, named y<number>
  private final BitSet proofAuxiliaries = new BitSet();
  // the clauses of addClause, for the OPB model
  private final List<IntVar[][]> proofClauses = new ArrayList<>();

  /**
   * The most terms the OPB model of a proof may have; the system property {@code
   * jacop.lcg.proofTerms} sets it.
   */
  private static final long PROOF_TERMS = Long.getLong("jacop.lcg.proofTerms", 20_000_000L);

  /**
   * Whether the proof names the constraint behind each explanation in a comment and writes each
   * conflict clause as a step, for debugging.
   */
  private static final boolean PROOF_TRACE = Boolean.getBoolean("jacop.lcg.proofTrace");

  /**
   * Writes a VeriPB proof of the search ({@link VeriPbProof}) and the OPB model it is checked
   * against ({@link OpbEncoder}): the model as the store holds it when the search starts, so its
   * root propagation and the translation to the store are not checked. Under a proof, minimisation
   * is branch and bound after the core-guided phase, whose cores, totalizers and lower bounds the
   * proof derives ({@link CoreProof}) without its at-most-one groups; lower-bound runs,
   * neighbourhood runs and a shared bound, which assume what the proof cannot state, are off. A
   * search stopped by a limit concludes the lower bound it proved. Set it right after the solver is
   * built; {@link #solve} and {@link #minimize} write the model when they start and the conclusion
   * when they end, and close both outputs. It also tells the store's constraints that a proof is
   * logged ({@link Store#setProofLogging}); the constructor propagates the store before, so set
   * that on the store before the solver is built too, or a root failure by a rule the proof cannot
   * derive concludes nothing.
   *
   * <p>With a {@link Store#setProofRefusal} handler on the store, a model with a constraint the OPB
   * model cannot state ({@link #proofUnsupported}) is refused here: both outputs are closed with
   * nothing written to them, the handler is told why, and the solver logs no proof. A constraint
   * without an encoding found only when the proof starts closes them too and tells the handler
   * before {@link #solve} or {@link #minimize} throw.
   *
   * @param model where the OPB model goes
   * @param out where the proof goes
   */
  public void setProof(OutputStream model, OutputStream out) {
    Consumer<String> refusal = store.proofRefusal();
    String unsupported = refusal == null ? null : proofUnsupported();
    if (unsupported != null) {
      closeProofOutputs(model, out);
      refusal.accept(unsupported);
      return;
    }
    store.setProofLogging(true);
    proofModel = model;
    proof = new VeriPbProof(out, this::proofName);
    sat.setProof(proof);
  }

  /**
   * Derives the root propagation in the proof: the OPB model is stated over the domains a trail had
   * when it was attached to the store, before the propagation, and the proof derives each change
   * the trail recorded at the root as a unit. Changes without a reason, or by a constraint the
   * model cannot state, narrow the model's domains instead. The trail is detached here; attach it
   * after the model's constraints are imposed, before the store propagates them.
   *
   * @param rootTrail the trail of the root propagation
   */
  public void setRootTrail(AtomicTrail rootTrail) {
    rootTrail.detach();
    this.rootTrail = rootTrail;
  }

  /**
   * Writes the proof that the propagation of a store at the root fails: the OPB model over the
   * domains the root trail was attached with, the changes of the propagation as units, and the
   * failure of the constraint that failed.
   *
   * @param store the store, whose propagation has just failed
   * @param rootTrail the trail of the propagation
   * @param model where the OPB model goes
   * @param out where the proof goes
   */
  public static void proveRootFailure(
      Store store, AtomicTrail rootTrail, OutputStream model, OutputStream out) {
    Constraint failed = store.recentlyFailedConstraint;
    store.clearChanged();
    LcgSolver solver = new LcgSolver(store);
    solver.setRootTrail(rootTrail);
    solver.setProof(model, out);
    solver.rootFailed = true;
    solver.failedAtRoot = failed;
    solver.finishProof(CdclSolver.UNSAT, false);
  }

  /**
   * Returns the proof writer, for its statistics.
   *
   * @return the proof, or null
   */
  public VeriPbProof proof() {
    return proof;
  }

  // the OPB name of a solver variable
  private String proofName(int dimacsVar) {
    int i = litVar[dimacsVar];
    if (i < 0) {
      if (proofAuxiliaries.get(dimacsVar)) {
        return "y" + dimacsVar;
      }
      throw new IllegalStateException("an auxiliary variable in a proof");
    }
    return litKind[dimacsVar] == GE_KIND
        ? OpbEncoder.ge(i, litValue[dimacsVar])
        : OpbEncoder.eq(i, litValue[dimacsVar]);
  }

  /**
   * Returns every constraint of the store, for the OPB model: those of the variables' domains, the
   * watched-literal constraints, the value watchers and the constraints registered as unlisted
   * (such as a LinearBool of many terms, which watches values only once it propagates), which the
   * store's constraint list does not have.
   */
  private Set<Constraint> proofConstraints() {
    Set<Constraint> constraints = new LinkedHashSet<>(store.getConstraints());
    constraints.addAll(store.watchedLiteralConstraints());
    for (int i = 0; i < store.size(); i++) {
      constraints.addAll(store.valueWatchers(store.vars[i]));
    }
    constraints.addAll(store.unlistedConstraints());
    return constraints;
  }

  /** Writes the OPB model and starts the proof, once. */
  private void startProof() {
    if (proof == null || proofStarted) {
      return;
    }
    proofStarted = true;
    proofTrail = trail;
    proofDomains = root;
    Set<Constraint> constraints = proofConstraints();
    for (Constraint c : constraints) {
      if (c instanceof Circuit circuit) {
        // the proof derives cuts of the graph, not dominator reasons
        circuit.cutReasonsOnly();
      }
    }
    IntDomain[] domains = root;
    List<Integer> derived = new ArrayList<>();
    int axioms = 0;
    int localLate = 0;
    if (rootTrail != null) {
      localLate = rootTrail.lateVariables();
      domains = new IntDomain[vars.length];
      for (int i = 0; i < vars.length; i++) {
        domains[i] = vars[i] == null ? null : rootTrail.rootDomain(vars[i]);
      }
      Map<Constraint, Boolean> encodable = new IdentityHashMap<>();
      for (Constraint c : constraints) {
        encodable.put(c, true);
      }
      List<Integer> axiomEntries = new ArrayList<>();
      OpbEncoder probe = new OpbEncoder(vars, root, trail::id, PROOF_TERMS);
      for (int e = 0; e < rootTrail.size() && rootTrail.level(e) <= baseLevel; e++) {
        int i = trail.id(rootTrail.variable(e));
        Constraint c = rootTrail.reason(e);
        if (i >= vars.length || vars[i] == null) {
          continue;
        }
        if (c != null && encodable.computeIfAbsent(c, probe::encodes)) {
          constraints.add(c);
          derived.add(e);
        } else {
          axiomEntries.add(e);
        }
      }
      if (failedAtRoot != null && !encodable.computeIfAbsent(failedAtRoot, probe::encodes)) {
        failedAtRoot = null;
      } else if (failedAtRoot != null) {
        constraints.add(failedAtRoot);
      }
      // the changes the proof cannot derive narrow the domains of the model
      for (int e : axiomEntries) {
        int i = trail.id(rootTrail.variable(e));
        int v = rootTrail.value(e);
        domains[i] =
            switch (rootTrail.kind(e)) {
              case AtomicTrail.GE -> domains[i].intersect(v, domains[i].max());
              case AtomicTrail.LE -> domains[i].intersect(domains[i].min(), v);
              default -> domains[i].subtract(v);
            };
        axioms++;
      }
    }
    StringBuilder names = new StringBuilder();
    OpbEncoder model;
    String tooLarge = null;
    try {
      long values = 0;
      for (int i = 0; i < vars.length && rootTrail != null; i++) {
        values += vars[i] == null ? 0 : (long) domains[i].max() - domains[i].min() + 1;
      }
      // the order and value lines of a domain cost about 8 terms per value
      if (8 * values > PROOF_TERMS) {
        throw new OpbEncoder.TooLarge("its domains have " + values + " values");
      }
      model = proofModel(domains, constraints, names);
    } catch (OpbEncoder.TooLarge e) {
      if (rootTrail == null) {
        throw e;
      }
      // the domains the model states are too wide: it is stated after root propagation instead
      tooLarge = e.getMessage();
      rootTrail = null;
      failedAtRoot = null;
      domains = root;
      names.setLength(0);
      constraints = proofConstraints();
      model = proofModel(domains, constraints, names);
    }
    String objectiveLine = objective >= 0 ? model.objective(vars[objective]) : null;
    try {
      model.write(proofModel, objectiveLine, names);
      proofModel.close();
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
    proof.start(model.numConstraints());
    if (rootTrail != null) {
      proofRoot(domains, derived, axioms, localLate);
    } else if (tooLarge != null) {
      proof.comment("root propagation not derived: over the domains before it, " + tooLarge);
    }
    if (rootFailed) {
      // the store failed at the root, which the proof does not derive
      proof.comment(
          "the store failed at the root"
              + (failedAtRoot == null ? "" : ", in " + failedAtRoot.id())
              + (clauseFailedAtRoot ? ", in a clause" : ""));
    }
  }

  /** Encodes the constraints over the domains, and names the variables in comments. */
  private OpbEncoder proofModel(
      IntDomain[] domains, Set<Constraint> constraints, StringBuilder names) {
    OpbEncoder model = new OpbEncoder(vars, domains, trail::id, PROOF_TERMS);
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] != null && !domains[i].singleton()) {
        names.append("* x").append(i).append(" is ").append(vars[i].id()).append(' ');
        names.append(domains[i]).append('\n');
      }
    }
    model.variables();
    for (Constraint c : constraints) {
      model.constraint(c);
      if (c instanceof Cumulative cumulative) {
        // some reasons of time-table edge finding and time-table disjunctive reasoning need a case
        // split over starts that neither unit propagation on the load lines nor the sum of one
        // overloaded window (proofEnergy) gives, and VeriPB rejected proofs of rectangle-packing
        // and pillars-and-planks at them; the time-table, overload and edge-finding rules stay
        cumulative.doTimeTableEdgeFind(false);
        cumulative.doTimeTableDisjunctive(false);
      }
    }
    for (IntVar[][] clause : proofClauses) {
      model.solverClause(clause[0], clause[1]);
    }
    proofCardinality = model.cardinalityLines();
    proofEqualities = model.equalityLines();
    proofAllEqualities = model.allEqualityLines();
    proofCircuits = model.circuitLines();
    proofTimetables = model.timetableLines();
    proofLinearLines = model.linearLines();
    proofChains = model.chainLines();
    proofModelDomains = domains;
    if (!model.unsupported().isEmpty()) {
      refuseStartedProof(
          "proof logging does not support " + String.join(", ", model.unsupported()));
    }
    return model;
  }

  // a constraint without an encoding found when the proof starts: the outputs are closed with
  // nothing written to them, and the store's handler is told before the exception
  private void refuseStartedProof(String reason) {
    Consumer<String> refusal = store.proofRefusal();
    if (refusal != null) {
      closeProofOutputs(proofModel, null);
      try {
        // the proof keeps its steps until its header, which is not written
        proof.drop();
      } catch (IOException e) {
        throw new UncheckedIOException(e);
      }
      refusal.accept(reason);
    }
    throw new UnsupportedOperationException(reason);
  }

  private static void closeProofOutputs(OutputStream model, OutputStream out) {
    try {
      model.close();
      if (out != null) {
        out.close();
      }
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
  }

  /**
   * Returns why a proof of the store's constraints, as they are now, cannot be written: the classes
   * of the constraints the OPB model cannot state. Call it before {@link #setProof}, so that a
   * model without a proof is solved as without one and no file is opened for it.
   *
   * @return the reason, as the exception of {@link #solve} gives it, or null when every constraint
   *     can be stated
   */
  public String proofUnsupported() {
    OpbEncoder probe = new OpbEncoder(vars, root, trail::id, PROOF_TERMS);
    try {
      probe.variables();
      for (Constraint c : proofConstraints()) {
        probe.constraint(c);
      }
    } catch (OpbEncoder.TooLarge e) {
      // over the domains after the root propagation, where the proof states the model when the
      // domains before it are too wide: the proof would be refused too
      return e.getMessage();
    }
    return probe.unsupported().isEmpty()
        ? null
        : "proof logging does not support " + String.join(", ", probe.unsupported());
  }

  /**
   * Derives the changes of the root propagation, in their order, each as a unit from the units
   * before it: unit propagation over the reason's encoding gives it, as it gives an explanation in
   * the search, with the steps of {@link #proofCardinality} and {@link #proofLinearBounds}.
   */
  private void proofRoot(IntDomain[] domains, List<Integer> derived, int axioms, int late) {
    proof.comment(
        derived.size()
            + " root changes derived, "
            + axioms
            + " taken into the model's domains, "
            + late
            + " variables first seen after the root trail, stated with their root domains");
    IntDomain[] reached = domains.clone();
    proofTrail = rootTrail;
    proofDomains = reached;
    EntryList none = new EntryList();
    for (int e : derived) {
      int i = trail.id(rootTrail.variable(e));
      int v = rootTrail.value(e);
      IntDomain d = reached[i];
      IntDomain next =
          switch (rootTrail.kind(e)) {
            case AtomicTrail.GE -> d.intersect(v, d.max());
            case AtomicTrail.LE -> d.intersect(d.min(), v);
            default -> d.subtract(v);
          };
      if (next.getSize() == d.getSize()) {
        continue;
      }
      Constraint c = rootTrail.reason(e);
      proofCardinality(c, none, 0, e);
      proofCircuit(c, none, 0, e);
      proofEnergy(c, none, 0, e);
      if (c instanceof Knapsack k) {
        // the row of the reason, which the root propagation did not ask for
        k.explain(rootTrail, e, new EntryList());
      }
      if (c instanceof LinearRelaxation r) {
        // the form of the reason and its certificate, which the root propagation did not ask for
        r.explain(rootTrail, e, new EntryList());
        proofLp(c, none, 0, e);
      }
      proofLinearBounds(c, none, 0, e);
      proof.lemma(RUP_ONE + proofAtom(e, 0) + CLAUSE_END);
      reached[i] = next;
    }
    if (rootFailed && failedAtRoot != null) {
      proofCardinality(failedAtRoot, none, 0, -1);
      proofCircuit(failedAtRoot, none, 0, -1);
      proofEnergy(failedAtRoot, none, 0, -1);
      if (failedAtRoot instanceof Knapsack k) {
        k.explainFailure(rootTrail, new EntryList());
      }
      if (failedAtRoot instanceof LinearRelaxation r) {
        r.explainFailure(rootTrail, new EntryList());
        proofLp(failedAtRoot, none, 0, -1);
      }
      proofLinearBounds(failedAtRoot, none, 0, -1);
      rootRefuted = true;
    }
    proofTrail = trail;
    proofDomains = root;
  }

  /**
   * Logs the explanation of an atom the solver does not have, which a conflict clause replaces by
   * its reason: unit propagation over the model derives the atom from its reason, but not the
   * conflict clause from the atoms of the reasons, since a bound of an integer is several order
   * literals. The lemma {@code reason -> atom} is the step between.
   */
  private void proofLemma(int entry, EntryList reason, int from, int extra) {
    String atom = proofAtom(entry, 0);
    if ("1".equals(atom)) {
      return;
    }
    StringBuilder s = new StringBuilder(RUP_ONE).append(atom);
    // several atoms of a reason can be one literal of the model, written once
    Set<String> written = new HashSet<>();
    written.add(atom);
    for (int k = from; k < reason.size(); k++) {
      String r = proofAtom(reason.get(k), reason.slack(k));
      String negated = r.startsWith("~") ? r.substring(1) : "~" + r;
      if (!"1".equals(r) && written.add(negated)) {
        s.append(" 1 ").append(negated);
      }
    }
    if (extra != 0) {
      String name = proofName(Math.abs(extra));
      s.append(" 1 ").append(extra > 0 ? "~" + name : name);
    }
    proof.lemma(s.append(CLAUSE_END));
  }

  /**
   * Writes the steps that make a reason or a failure of a cardinality constraint (all different or
   * global cardinality) a rup step. Under its hypotheses, the atoms of the reason and the negated
   * atom, the flow network source to variables (each exactly 1), variables to their values left,
   * values to sink (the bounds of their counters) has no feasible flow, and a minimum cut A of it
   * is violated: the lower bounds into A exceed the capacities out of A. Without the source and the
   * sink in A, the variables S of A have fewer places than there are of them: the clauses "each of
   * S takes one of its values left" added to the upper lines of the values of A are false under the
   * hypotheses. With both, the values W outside A need more variables than can take them: the lower
   * lines of W added to the at-most-one lines of the variables outside A are false.
   *
   * @param c the constraint
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   */
  private void proofCardinality(Constraint c, EntryList atoms, int from, int entry) {
    OpbEncoder.CardinalityLines lines = proofCardinality.get(c);
    if (lines == null || !proofStarted) {
      return;
    }
    int[] variables = lines.variables;
    int[] values = lines.values;
    int n = variables.length;
    int m = values.length;
    IntDomain[] dom = new IntDomain[n];
    StringBuilder[] literals = new StringBuilder[n];
    hypotheses(lines.position, variables, atoms, from, entry, dom, literals);
    int[] counters = lines.counters;
    IntDomain[] count = new IntDomain[m];
    for (int k = 0; k < m; k++) {
      count[k] =
          counters[k] < 0
              ? new IntervalDomain(lines.low[k], lines.up[k])
              : proofDomains[counters[k]];
    }
    int[] freeCounter = new int[m];
    Arrays.fill(freeCounter, -1);
    StringBuilder[] counterLiterals = new StringBuilder[m];
    if (!lines.counterPosition.isEmpty()) {
      lines.counterPosition.forEach((i, k) -> freeCounter[k] = i);
      IntDomain[] restricted = new IntDomain[m];
      int[] ids = new int[m];
      for (int k = 0; k < m; k++) {
        ids[k] = freeCounter[k] < 0 ? counters[k] : freeCounter[k];
      }
      hypotheses(lines.counterPosition, ids, atoms, from, entry, restricted, counterLiterals);
      for (int k = 0; k < m; k++) {
        if (freeCounter[k] >= 0) {
          count[k] =
              proofCounterBounds(
                  freeCounter[k],
                  restricted[k],
                  values[k],
                  dom,
                  null,
                  literals,
                  counterLiterals[k]);
        }
      }
    }
    Map<Integer, Integer> valueIndex = new HashMap<>();
    for (int k = 0; k < m; k++) {
      valueIndex.put(values[k], k);
    }
    // the values not counted by an open constraint are free: any number of variables take them,
    // or as many as the rest counts, when one does: then all of them are one node
    Map<Integer, Integer> freeValues = new HashMap<>();
    int restNode = n + m + 2;
    for (int j = 0; j < n && !lines.closed; j++) {
      for (ValueEnumeration e = dom[j].valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        if (!valueIndex.containsKey(v)) {
          freeValues.putIfAbsent(v, lines.rest >= 0 ? restNode : n + m + 2 + freeValues.size());
        }
      }
    }
    IntDomain restDomain = null;
    StringBuilder[] restLiterals = new StringBuilder[1];
    if (lines.rest >= 0) {
      IntDomain[] restricted = new IntDomain[1];
      hypotheses(
          Map.of(lines.rest, 0),
          new int[] {lines.rest},
          atoms,
          from,
          entry,
          restricted,
          restLiterals);
      restDomain = restricted[0];
      if (restDomain.isEmpty()) {
        return;
      }
    }
    Cardinality cardinality =
        new Cardinality(lines, dom, literals, valueIndex, freeValues, restDomain, restNode);
    if (!proofCardinalityCut(cardinality, count)) {
      StringBuilder clause = new StringBuilder();
      for (StringBuilder l : literals) {
        clause.append(l);
      }
      for (StringBuilder l : counterLiterals) {
        clause.append(l == null ? "" : l);
      }
      clause.append(restLiterals[0] == null ? "" : restLiterals[0]);
      proofCardinalitySplit(cardinality, count, freeCounter, clause, PROOF_SPLIT_LEAVES);
    }
  }

  /** What the flow of a cardinality reason is built from, but the counts. */
  private static final class Cardinality {
    private final OpbEncoder.CardinalityLines lines;
    private final IntDomain[] dom;
    private final StringBuilder[] literals;
    private final Map<Integer, Integer> valueIndex;
    private final Map<Integer, Integer> freeValues;
    private final IntDomain restDomain;
    private final int restNode;

    Cardinality(
        OpbEncoder.CardinalityLines lines,
        IntDomain[] dom,
        StringBuilder[] literals,
        Map<Integer, Integer> valueIndex,
        Map<Integer, Integer> freeValues,
        IntDomain restDomain,
        int restNode) {
      this.lines = lines;
      this.dom = dom;
      this.literals = literals;
      this.valueIndex = valueIndex;
      this.freeValues = freeValues;
      this.restDomain = restDomain;
      this.restNode = restNode;
    }
  }

  /**
   * Splits a cardinality reason whose flow has no violated cut on the values of a counter with a
   * hole, as {@link #proofRowSplit} splits a row: the flow sees the counter's interval only (the
   * counts of 0, 1 and 2 in {0, 2, 3}, {0, 2, 3} and {0, 3} over three variables leave only 2 three
   * times, while 0..3 leaves more). Each case is a cut with the counter at one value, then a lemma
   * with the negated value literal.
   *
   * @return whether every case was refuted
   */
  private boolean proofCardinalitySplit(
      Cardinality cardinality,
      IntDomain[] count,
      int[] freeCounter,
      CharSequence clause,
      int leaves) {
    int pick = -1;
    for (int k = 0; k < count.length; k++) {
      IntDomain d = count[k];
      if (freeCounter[k] >= 0
          && d.getSize() > 1
          && d.getSize() < (long) d.max() - d.min() + 1
          && (pick < 0 || d.getSize() < count[pick].getSize())) {
        pick = k;
      }
    }
    if (pick < 0 || count[pick].getSize() > leaves) {
      return false;
    }
    int counter = freeCounter[pick];
    int cases = count[pick].getSize();
    for (ValueEnumeration e = count[pick].valueEnumeration(); e.hasMoreElements(); ) {
      int v = e.nextElement();
      IntDomain[] fixed = count.clone();
      fixed[pick] = new IntervalDomain(v, v);
      StringBuilder caseClause = new StringBuilder(clause);
      if (proofDomains[counter].contains(v) && !proofDomains[counter].singleton()) {
        caseClause.append(" 1 ~").append(OpbEncoder.eq(counter, v));
      }
      if (!proofCardinalityCut(cardinality, fixed)
          && !proofCardinalitySplit(cardinality, fixed, freeCounter, caseClause, leaves / cases)) {
        return false;
      }
      proof.lemma("rup" + caseClause + CLAUSE_END);
    }
    return true;
  }

  /**
   * Writes the pol step of a violated cut of the flow of a cardinality reason with the given
   * counts.
   *
   * @return whether the counts are refuted: a count out of range or a violated cut
   */
  private boolean proofCardinalityCut(Cardinality cardinality, IntDomain[] count) {
    OpbEncoder.CardinalityLines lines = cardinality.lines;
    int[] variables = lines.variables;
    int[] values = lines.values;
    int n = variables.length;
    int m = values.length;
    IntDomain[] dom = cardinality.dom;
    StringBuilder[] literals = cardinality.literals;
    Map<Integer, Integer> valueIndex = cardinality.valueIndex;
    Map<Integer, Integer> freeValues = cardinality.freeValues;
    IntDomain restDomain = cardinality.restDomain;
    int restNode = cardinality.restNode;
    int freeNodes = lines.rest >= 0 ? 1 : freeValues.size();
    // nodes: source 0, sink 1, variables, values, free values, the source and sink of lower bounds
    int source = n + m + 2 + freeNodes;
    int sink = source + 1;
    Flow flow = new Flow(sink + 1);
    for (int j = 0; j < n; j++) {
      flow.add(0, 2 + j, 1, 1);
      for (ValueEnumeration e = dom[j].valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        Integer k = valueIndex.get(v);
        Integer node = freeValues.get(v);
        if (k != null) {
          flow.add(2 + j, 2 + n + k, 0, 1);
        } else if (node != null) {
          flow.add(2 + j, node, 0, 1);
        }
      }
    }
    if (restDomain != null) {
      flow.add(restNode, 1, Math.max(0, restDomain.min()), Math.min(n, restDomain.max()));
    } else {
      for (int node : freeValues.values()) {
        flow.add(node, 1, 0, n);
      }
    }
    for (int k = 0; k < m; k++) {
      if (count[k].isEmpty()) {
        return true;
      }
      int lo = Math.max(0, count[k].min());
      int hi = Math.min(n, count[k].max());
      if (lo > hi) {
        return true;
      }
      flow.add(2 + n + k, 1, lo, hi);
    }
    flow.add(1, 0, 0, n + 1);
    boolean[] cut = flow.violatedCut(source, sink);
    if (cut == null) {
      return false;
    }
    StringBuilder pol = new StringBuilder();
    int operands = 0;
    if (!cut[0] && !cut[1]) {
      for (int k = 0; k < m; k++) {
        if (cut[2 + n + k]) {
          String operand = lines.upper[k] > 0 ? Long.toString(lines.upper[k]) : null;
          for (int j = 0; operand == null && j < n; j++) {
            // a value only one variable can take: the axiom ~[x = v] >= 0 stands for its line
            if (cut[2 + j]
                && !proofDomains[variables[j]].singleton()
                && proofDomains[variables[j]].contains(values[k])) {
              operand = "~" + OpbEncoder.eq(variables[j], values[k]);
            }
          }
          if (operand != null) {
            pol.append(operands++ == 0 ? "" : " ").append(operand).append(operands > 1 ? " +" : "");
          }
        }
      }
      if (restDomain != null && cut[restNode]) {
        pol.append(operands++ == 0 ? "" : " ").append(lines.restUpper);
        pol.append(operands > 1 ? " +" : "");
      }
      for (int j = 0; j < n; j++) {
        int i = variables[j];
        if (!cut[2 + j] || proofDomains[i].singleton()) {
          continue;
        }
        StringBuilder takes = new StringBuilder("rup");
        for (ValueEnumeration e = dom[j].valueEnumeration(); e.hasMoreElements(); ) {
          takes.append(" 1 ").append(OpbEncoder.eq(i, e.nextElement()));
        }
        long id = proof.lemma(takes.append(literals[j]).append(CLAUSE_END));
        pol.append(operands++ == 0 ? "" : " ").append(id).append(operands > 1 ? " +" : "");
      }
    } else if (cut[0] && cut[1]) {
      for (int k = 0; k < m; k++) {
        if (!cut[2 + n + k] && lines.lower[k] > 0) {
          pol.append(operands++ == 0 ? "" : " ").append(lines.lower[k]);
          pol.append(operands > 1 ? " +" : "");
        }
      }
      if (restDomain != null && !cut[restNode]) {
        pol.append(operands++ == 0 ? "" : " ").append(lines.restLower);
        pol.append(operands > 1 ? " +" : "");
      }
      for (int j = 0; j < n; j++) {
        if (!cut[2 + j] && lines.atMostOne[j] > 0) {
          pol.append(operands++ == 0 ? "" : " ").append(lines.atMostOne[j]);
          pol.append(operands > 1 ? " +" : "");
        }
      }
    }
    if (operands >= 2) {
      proof.pol(pol);
    }
    return true;
  }

  /**
   * Writes the bounds of the counter of a {@link Count} under the hypotheses of a clause, when the
   * counter has a hole: its row sum [x_j = v] - counter = 0 counts value literals, which unit
   * propagation does not round into the counter's order literals.
   */
  private void proofCountBounds(Count c, EntryList atoms, int from, int entry) {
    IntVar[] list = c.countedVariables();
    int counter = trail.id(c.functionalResult());
    // a variable listed k times is one term of weight k in the row, as OpbEncoder writes it
    Map<Integer, Integer> position = new HashMap<>();
    int[] ids = new int[list.length + 1];
    int[] weight = new int[list.length];
    int n = 0;
    for (IntVar x : list) {
      int id = trail.id(x);
      if (id == counter) {
        return; // the counter in the list: not encoded as one row
      }
      Integer j = position.putIfAbsent(id, n);
      if (j == null) {
        ids[n] = id;
        weight[n++] = 1;
      } else {
        weight[j]++;
      }
    }
    position.put(counter, n);
    ids[n] = counter;
    ids = Arrays.copyOf(ids, n + 1);
    IntDomain[] dom = new IntDomain[n + 1];
    StringBuilder[] literals = new StringBuilder[n + 1];
    hypotheses(position, ids, atoms, from, entry, dom, literals);
    proofCounterBounds(
        counter,
        dom[n],
        c.countedValue(),
        Arrays.copyOf(dom, n),
        Arrays.copyOf(weight, n),
        Arrays.copyOf(literals, n),
        literals[n]);
  }

  /**
   * Writes the bounds of a counter with a hole in its domain under the hypotheses of a clause: at
   * least the variables fixed to its value and at most those that can take it. The flow of {@link
   * #proofCardinality} sees the counter's interval only, and unit propagation over the order
   * literals of the counter does not reach a bound from the count of the value literals (the count
   * of 2 in [2, 0, x] with x != 2 is 1, a hole of a counter in {0, 2}). The hole can be the model's
   * or a hypothesis's (counter != 1 with the count pinned to 1).
   *
   * @param weight how many times each variable is listed, or null for once each
   * @return the restricted domain within the bounds written
   */
  private IntDomain proofCounterBounds(
      int counter,
      IntDomain restricted,
      int value,
      IntDomain[] dom,
      int[] weight,
      StringBuilder[] literals,
      StringBuilder own) {
    IntDomain d = proofDomains[counter];
    if (d.getSize() == (long) d.max() - d.min() + 1
        && (restricted.isEmpty()
            || restricted.getSize() == (long) restricted.max() - restricted.min() + 1)) {
      return restricted;
    }
    int fixed = 0;
    int possible = 0;
    StringBuilder clause = new StringBuilder(own == null ? "" : own);
    for (int j = 0; j < dom.length; j++) {
      if (dom[j].contains(value)) {
        int w = weight == null ? 1 : weight[j];
        possible += w;
        if (dom[j].singleton()) {
          fixed += w;
        }
      }
      clause.append(literals[j]);
    }
    // the bounds written are unit propagated (the order literals step over the holes), so the
    // flow takes them too: a split on the counter's values (proofCardinalitySplit) otherwise
    // spends its cases on values these bounds rule out, and a case the flow cannot refute fails
    // the clause (a global cardinality failure under x = -1 twice and count(-1) in {0, 1, 3})
    IntDomain bounded = restricted;
    if (proofBound(counter, clause, fixed, true) > 0) {
      bounded = bounded.intersect(fixed, IntDomain.MAX_INT);
    }
    if (proofBound(counter, clause, possible, false) > 0) {
      bounded = bounded.intersect(IntDomain.MIN_INT, possible);
    }
    return bounded;
  }

  /**
   * A flow network with lower bounds on its arcs, for the cuts of {@link #proofCardinality}: an arc
   * u to v with bounds l..h becomes one of capacity h - l, with l moved to arcs from the source of
   * the lower bounds to v and from u to their sink.
   */
  private static final class Flow {
    private final int[] head;
    private int[] to = new int[64];
    private int[] capacity = new int[64];
    private int[] next = new int[64];
    private int arcs;
    private final int[] excess;

    Flow(int nodes) {
      head = new int[nodes];
      Arrays.fill(head, -1);
      excess = new int[nodes];
    }

    void add(int u, int v, int lower, int upper) {
      arc(u, v, upper - lower);
      excess[v] += lower;
      excess[u] -= lower;
    }

    private void arc(int u, int v, int c) {
      if (arcs + 2 > to.length) {
        to = Arrays.copyOf(to, 2 * to.length);
        capacity = Arrays.copyOf(capacity, 2 * capacity.length);
        next = Arrays.copyOf(next, 2 * next.length);
      }
      // the arc and its reverse, at a and a + 1 (a ^ 1 finds one from the other)
      int a = arcs;
      to[a] = v;
      capacity[a] = c;
      next[a] = head[u];
      head[u] = a;
      to[a + 1] = u;
      capacity[a + 1] = 0;
      next[a + 1] = head[v];
      head[v] = a + 1;
      arcs += 2;
    }

    /**
     * Returns the nodes of a violated cut, reachable from the source of the lower bounds once the
     * flow is maximal, or null when a feasible flow exists.
     */
    boolean[] violatedCut(int source, int sink) {
      int demand = 0;
      for (int v = 0; v < source; v++) {
        if (excess[v] > 0) {
          arc(source, v, excess[v]);
          demand += excess[v];
        } else if (excess[v] < 0) {
          arc(v, sink, -excess[v]);
        }
      }
      // Dinic: a blocking flow along the shortest paths of the residual graph in each phase
      int nodes = head.length;
      int[] distance = new int[nodes];
      int[] current = new int[nodes];
      int[] queue = new int[nodes];
      int total = 0;
      while (levels(source, sink, distance, queue)) {
        System.arraycopy(head, 0, current, 0, nodes);
        for (int pushed;
            (pushed = block(source, sink, Integer.MAX_VALUE, distance, current)) > 0; ) {
          total += pushed;
        }
      }
      if (total == demand) {
        return null;
      }
      // the nodes the last breadth-first search reached: those reachable in the residual graph
      boolean[] seen = new boolean[source];
      for (int v = 0; v < source; v++) {
        seen[v] = distance[v] >= 0;
      }
      return seen;
    }

    // the distances from the source in the residual graph; tells whether the sink is reached
    private boolean levels(int source, int sink, int[] distance, int[] queue) {
      Arrays.fill(distance, -1);
      distance[source] = 0;
      int first = 0;
      int last = 0;
      queue[last++] = source;
      while (first < last) {
        int u = queue[first++];
        for (int a = head[u]; a >= 0; a = next[a]) {
          if (capacity[a] > 0 && distance[to[a]] < 0) {
            distance[to[a]] = distance[u] + 1;
            queue[last++] = to[a];
          }
        }
      }
      return distance[sink] >= 0;
    }

    // a path of increasing distances, each arc tried once per phase from current[u]
    private int block(int u, int sink, int limit, int[] distance, int[] current) {
      if (u == sink) {
        return limit;
      }
      for (; current[u] >= 0; current[u] = next[current[u]]) {
        int a = current[u];
        int v = to[a];
        if (capacity[a] > 0 && distance[v] == distance[u] + 1) {
          int pushed = block(v, sink, Math.min(limit, capacity[a]), distance, current);
          if (pushed > 0) {
            capacity[a] -= pushed;
            capacity[a ^ 1] += pushed;
            return pushed;
          }
        }
      }
      return 0;
    }
  }

  /**
   * Writes the step that makes an energy reason of a time-indexed cumulative a rup step. Under the
   * hypotheses of the clause each task starts in [lo, hi]; a window [a, b) where the tasks need
   * more energy than the limit gives is overloaded by the sum of the load lines at its time points,
   * with each needing task's use times the definitions of its covering literals, which turn its
   * load into order literals of its start, and times the order lines that pair the literals the
   * hypotheses leave free, so that only the energy the task needs at least is left. Unit
   * propagation on the sum finds the overload. A reason that a time point overloaded by the
   * compulsory parts gives is a rup step as it is.
   *
   * @param c the constraint
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   */
  private void proofEnergy(Constraint c, EntryList atoms, int from, int entry) {
    OpbEncoder.TimetableLines lines = proofTimetables.get(c);
    if (lines == null || !proofStarted) {
      return;
    }
    int[] starts = lines.starts();
    int n = starts.length;
    // a start of several tasks is one variable of the hypotheses (two tasks at x, x in 1..2, need
    // the energy of both in 1..3), whose domain each of its tasks takes
    int[] slot = new int[n + 1];
    Map<Integer, Integer> position = new HashMap<>();
    for (int j = 0; j <= n; j++) {
      int variable = j < n ? starts[j] : lines.limit();
      Integer seen = position.putIfAbsent(variable, position.size());
      slot[j] = seen == null ? position.size() - 1 : seen;
    }
    if (slot[n] != position.size() - 1) {
      return; // the limit is a start
    }
    int[] variables = new int[position.size()];
    position.forEach((variable, j) -> variables[j] = variable);
    IntDomain[] unique = new IntDomain[variables.length];
    hypotheses(
        position, variables, atoms, from, entry, unique, new StringBuilder[variables.length]);
    IntDomain[] dom = new IntDomain[n + 1];
    for (int j = 0; j <= n; j++) {
      dom[j] = unique[slot[j]];
    }
    for (IntDomain x : dom) {
      if (x.isEmpty()) {
        return; // unit propagation empties the domain
      }
    }
    long cap = dom[n].max();
    int[] d = lines.durations();
    int[] r = lines.uses();
    if (proofSharedStarts(lines, slot, variables, unique, cap)) {
      return;
    }
    int[] lo = new int[n];
    int[] hi = new int[n];
    TreeMap<Long, Long> profile = new TreeMap<>();
    List<Long> left = new ArrayList<>();
    List<Long> right = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      lo[i] = dom[i].min();
      hi[i] = dom[i].max();
      if (d[i] > 0 && r[i] > 0) {
        if (hi[i] < (long) lo[i] + d[i]) {
          profile.merge((long) hi[i], (long) r[i], Long::sum);
          profile.merge((long) lo[i] + d[i], (long) -r[i], Long::sum);
        }
        left.add((long) lo[i]);
        left.add((long) hi[i]);
        right.add((long) lo[i] + d[i]);
        right.add((long) hi[i] + d[i]);
      }
    }
    long load = 0;
    for (long change : profile.values()) {
      load += change;
      if (load > cap) {
        return; // a time point the compulsory parts overload
      }
    }
    // the narrowest overloaded window
    long a = 0;
    long b = 0;
    for (long x : new TreeSet<>(left)) {
      for (long y : new TreeSet<>(right)) {
        if (y <= x || b > a && y - x >= b - a) {
          continue;
        }
        long energy = 0;
        for (int i = 0; i < n; i++) {
          if (d[i] > 0 && r[i] > 0) {
            energy +=
                (long) r[i] * Math.min(overlap(lo[i], d[i], x, y), overlap(hi[i], d[i], x, y));
          }
        }
        if (energy > cap * (y - x)) {
          a = x;
          b = y;
        }
      }
    }
    if (b <= a) {
      return;
    }
    StringBuilder pol = new StringBuilder();
    int operands = 0;
    for (long t = a; t < b; t++) {
      Long id = lines.load().get(t);
      if (id != null) {
        pol.append(operands++ == 0 ? "" : " ").append(id).append(operands > 1 ? " +" : "");
      }
    }
    for (int i = 0; i < n; i++) {
      if (d[i] <= 0
          || r[i] <= 0
          || Math.min(overlap(lo[i], d[i], a, b), overlap(hi[i], d[i], a, b)) <= 0) {
        continue;
      }
      Map<Long, Long> covers = lines.covers().get(i);
      for (long t = a; t < b; t++) {
        Long id = covers.get(t);
        if (id != null) {
          pol.append(operands++ == 0 ? "" : " ").append(id);
          pol.append(r[i] == 1 ? "" : " " + r[i] + " *").append(operands > 1 ? " +" : "");
        }
      }
      // the load is r times [s >= u] over u in [a - d + 1, b - d] less those over [a + 1, b]; the
      // first ones lie before the second ones, and each free second one cancels against a free
      // first one by the order lines between them
      List<Long> first = new ArrayList<>();
      List<Long> second = new ArrayList<>();
      for (long u = Math.max(a - d[i] + 1, lo[i] + 1L); u <= Math.min(b - d[i], hi[i]); u++) {
        if (u < a + 1) {
          first.add(u);
        }
      }
      for (long u = Math.max(a + 1, lo[i] + 1L); u <= Math.min(b, hi[i]); u++) {
        if (u > b - d[i]) {
          second.add(u);
        }
      }
      int pairs = Math.min(first.size(), second.size());
      Map<Long, Long> multiplicity = new TreeMap<>();
      for (int k = 0; k < pairs; k++) {
        for (long v = first.get(k); v < second.get(k); v++) {
          multiplicity.merge(v, 1L, Long::sum);
        }
      }
      for (var e : multiplicity.entrySet()) {
        long id = proofChainLine(starts[i], (int) (long) e.getKey());
        if (id == 0) {
          return;
        }
        long k = r[i] * e.getValue();
        pol.append(operands++ == 0 ? "" : " ").append(id);
        pol.append(k == 1 ? "" : " " + k + " *").append(operands > 1 ? " +" : "");
      }
    }
    if (operands >= 2) {
      proof.pol(pol);
    }
  }

  /**
   * Writes the steps for tasks of one start variable whose uses together exceed the limit: they all
   * cover their start, so no value of it is possible. The time table encoding needs a case split on
   * the start for that, which unit propagation does not do, so each value v of the start under the
   * hypotheses gets the rup step {@code [s >= v] -> [s >= v + 1]} (with the limit above its bound
   * as a third literal), by the load line at v; the hypotheses' bounds of the start then meet by
   * unit propagation.
   *
   * @return whether such tasks were found and the steps written
   */
  private boolean proofSharedStarts(
      OpbEncoder.TimetableLines lines, int[] slot, int[] variables, IntDomain[] dom, long cap) {
    int[] starts = lines.starts();
    int[] d = lines.durations();
    int[] r = lines.uses();
    long[] use = new long[variables.length];
    int overloaded = -1;
    for (int i = 0; i < starts.length; i++) {
      if (d[i] > 0 && r[i] > 0) {
        use[slot[i]] += r[i];
        if (use[slot[i]] > cap) {
          overloaded = slot[i];
        }
      }
    }
    if (overloaded < 0) {
      return false;
    }
    int s = variables[overloaded];
    String limitAbove = proofAtLeast(lines.limit(), cap + 1);
    if ("1".equals(limitAbove)) {
      return false;
    }
    for (ValueEnumeration e = dom[overloaded].valueEnumeration(); e.hasMoreElements(); ) {
      int v = e.nextElement();
      StringBuilder step = new StringBuilder("rup");
      String from = proofAtLeast(s, v);
      String after = proofAtLeast(s, (long) v + 1);
      if (!"1".equals(from)) {
        step.append(" 1 ~").append(from);
      }
      if (!"0".equals(after)) {
        step.append(" 1 ").append(after);
      }
      if (!"0".equals(limitAbove)) {
        step.append(" 1 ").append(limitAbove);
      }
      proof.lemma(step.append(CLAUSE_END));
    }
    return true;
  }

  // the proof model's literal [x >= v] of variable i, or "1" or "0" when its root domain decides it
  private String proofAtLeast(int i, long v) {
    IntDomain d = proofModelDomains[i];
    if (d == null || v <= d.min()) {
      return "1";
    } else if (v > d.max()) {
      return "0";
    }
    return OpbEncoder.ge(i, (int) v);
  }

  /**
   * Writes the step that makes a reason of the linear relaxation a rup step. A relaxation built for
   * a proof ({@link LinearRelaxation#ofModel}) keeps, for each form it propagates, the rows it
   * combines and their integer multipliers ({@link LinearRelaxation.Certificate}): the form is the
   * {@code pol} sum of the lines of those rows' constraints times the multipliers, the line {@code
   * sum <= c} for a positive one and {@code sum >= c} for a negative one. Unit propagation on the
   * sum derives the reason, as on the line of a linear constraint, with the steps of {@link
   * #proofLinearBounds} past removed values. A line of a constraint folds the variables fixed at
   * the root into its constant, which the root units give back. The sums are deleted at the next
   * restart, after the clauses of their conflicts.
   *
   * @param c the constraint
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   */
  private void proofLp(Constraint c, EntryList atoms, int from, int entry) {
    if (!(c instanceof LinearRelaxation r) || !proofStarted || !r.certifies()) {
      return;
    }
    LinearRelaxation.Certificate certificate = r.certificate();
    if (certificate == null) {
      proof.comment("a reason of the linear relaxation without a certificate");
      return;
    }
    Constraint[] rows = certificate.rows();
    long[] multipliers = certificate.multipliers();
    StringBuilder pol = new StringBuilder();
    for (int k = 0; k < rows.length; k++) {
      long[] ids = proofLinearLines.get(rows[k]);
      long id = ids == null ? 0 : ids[multipliers[k] > 0 ? 1 : 0];
      if (id == 0) {
        proof.comment("a row of the linear relaxation without its line: " + rows[k].id());
        return;
      }
      long a = Math.abs(multipliers[k]);
      pol.append(k == 0 ? "" : " ").append(id).append(a == 1 ? "" : " " + a + " *");
      pol.append(k == 0 ? "" : " +");
    }
    if (rows.length > 1) {
      // one row is its line already, whatever its multiplier
      proofLpSteps.add(proof.pol(pol));
    }
    proofLinearBounds(certificate.form(), atoms, from, entry);
  }

  // deletes the sums of the linear relaxation, whose clauses are all written at a restart
  private void deleteLpSteps() {
    if (proof == null || proofLpSteps.isEmpty()) {
      return;
    }
    long[] ids = new long[proofLpSteps.size()];
    for (int k = 0; k < ids.length; k++) {
      ids[k] = proofLpSteps.get(k);
    }
    proofLpSteps.clear();
    proof.deleteSteps(ids);
  }

  // the time a task started at s with duration d spends in [a, b)
  private static long overlap(long s, long d, long a, long b) {
    return Math.max(0, Math.min(s + d, b) - Math.max(s, a));
  }

  /**
   * Writes the steps that make a cut reason of a circuit a rup step. Under the hypotheses of the
   * clause, the arcs left are those of the domains; a strongly connected component that no arc
   * leaves (a sink of the graph of components) is a set C of nodes whose circuit stays in C. When C
   * does not hold node 0, no node of C has a position after node 0: the clause "hypotheses imply
   * node i of C is not at position k" is a rup step for k from n - 1 down to 1, since the arcs from
   * i lead into C, whose nodes are not at k + 1. When C holds node 0, the nodes outside it have no
   * arc into them from C and, by the same steps backwards from node 0, no position before it. Unit
   * propagation then finds a node without a position.
   *
   * @param c the constraint
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   */
  private void proofCircuit(Constraint c, EntryList atoms, int from, int entry) {
    OpbEncoder.CircuitLines lines = proofCircuits.get(c);
    if (lines == null || !proofStarted) {
      return;
    }
    int[] variables = lines.variables();
    int n = variables.length;
    Map<Integer, Integer> position = new HashMap<>();
    for (int j = 0; j < n; j++) {
      position.put(variables[j], j);
    }
    IntDomain[] dom = new IntDomain[n];
    StringBuilder[] literals = new StringBuilder[n];
    hypotheses(position, variables, atoms, from, entry, dom, literals);
    int[][] successors = new int[n][];
    for (int i = 0; i < n; i++) {
      int[] s = new int[n];
      int count = 0;
      for (ValueEnumeration e = dom[i].valueEnumeration(); e.hasMoreElements(); ) {
        long j = (long) e.nextElement() - lines.offset();
        if (j >= 0 && j < n && j != i) {
          s[count++] = (int) j;
        }
      }
      if (count == 0) {
        return; // a node without a successor: unit propagation finds it
      }
      successors[i] = Arrays.copyOf(s, count);
    }
    int[] component = components(successors);
    if (component == null) {
      return; // one strongly connected component: not a cut reason
    }
    // a component that no arc leaves (forwards) or enters (backwards) without node 0, the smallest
    int count = 0;
    for (int k : component) {
      count = Math.max(count, k + 1);
    }
    boolean[] leaves = new boolean[count];
    boolean[] entered = new boolean[count];
    int[] size = new int[count];
    for (int v = 0; v < n; v++) {
      size[component[v]]++;
      for (int w : successors[v]) {
        if (component[w] != component[v]) {
          leaves[component[v]] = true;
          entered[component[w]] = true;
        }
      }
    }
    int localBest = -1;
    boolean forward = true;
    for (int k = 0; k < count; k++) {
      if (k != component[0]
          && (!leaves[k] || !entered[k])
          && (localBest < 0 || size[k] < size[localBest])) {
        localBest = k;
        forward = !leaves[k];
      }
    }
    // the hypotheses used: on the arcs out of the set forwards, into it backwards
    StringBuilder clause = new StringBuilder();
    for (int i = 0; i < n; i++) {
      if ((component[i] == localBest) == forward) {
        clause.append(literals[i]);
      }
    }
    String[][] p = forward ? lines.forward() : lines.reverse();
    for (int k = n - 1; k >= 1; k--) {
      for (int i = 1; i < n; i++) {
        if (component[i] == localBest && !"0".equals(p[i][k])) {
          proof.lemma("rup" + clause + " 1 " + PbModel.not(p[i][k]) + CLAUSE_END);
        }
      }
    }
  }

  /** The strongly connected component of each node of a graph, or null for one component. */
  private static int[] components(int[][] successors) {
    int n = successors.length;
    // Kosaraju: the finishing order of a depth-first search, then components on the reverse graph
    int[] order = new int[n];
    int finished = 0;
    boolean[] seen = new boolean[n];
    int[] stack = new int[n];
    int[] next = new int[n];
    for (int s = 0; s < n; s++) {
      if (seen[s]) {
        continue;
      }
      int sp = 0;
      stack[sp++] = s;
      seen[s] = true;
      next[s] = 0;
      while (sp > 0) {
        int v = stack[sp - 1];
        if (next[v] < successors[v].length) {
          int w = successors[v][next[v]++];
          if (!seen[w]) {
            seen[w] = true;
            next[w] = 0;
            stack[sp++] = w;
          }
        } else {
          order[finished++] = v;
          sp--;
        }
      }
    }
    int[] inCount = new int[n];
    for (int[] s : successors) {
      for (int w : s) {
        inCount[w]++;
      }
    }
    int[][] predecessors = new int[n][];
    for (int v = 0; v < n; v++) {
      predecessors[v] = new int[inCount[v]];
    }
    int[] fill = new int[n];
    for (int v = 0; v < n; v++) {
      for (int w : successors[v]) {
        predecessors[w][fill[w]++] = v;
      }
    }
    int[] component = new int[n];
    Arrays.fill(component, -1);
    int components = 0;
    for (int k = n - 1; k >= 0; k--) {
      int s = order[k];
      if (component[s] >= 0) {
        continue;
      }
      int sp = 0;
      stack[sp++] = s;
      component[s] = components;
      while (sp > 0) {
        int v = stack[--sp];
        for (int u : predecessors[v]) {
          if (component[u] < 0) {
            component[u] = components;
            stack[sp++] = u;
          }
        }
      }
      components++;
    }
    return components == 1 ? null : component;
  }

  /**
   * Restricts the root domains of some variables by the hypotheses of a clause: the atoms of a
   * reason and the negated atom it explains.
   *
   * @param position the position of each trail index among the variables
   * @param variables the trail indexes of the variables
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   * @param dom filled with the domain of each variable under the hypotheses
   * @param literals filled with the clause literals of each variable, each preceded by " 1 "
   * @return whether a hypothesis removes a value inside the bounds
   */
  private boolean hypotheses(
      Map<Integer, Integer> position,
      int[] variables,
      EntryList atoms,
      int from,
      int entry,
      IntDomain[] dom,
      StringBuilder[] literals) {
    for (int j = 0; j < variables.length; j++) {
      dom[j] = proofDomains[variables[j]];
      literals[j] = new StringBuilder();
    }
    boolean hole = false;
    for (int j = 0; j < variables.length; j++) {
      // a hole of the model's domains (and, while the root propagation is logged, a value it
      // removed) hides a bound from unit propagation as much as a removed value of the reason does
      hole |= dom[j].getSize() < (long) dom[j].max() - dom[j].min() + 1;
    }
    for (int k = from; k < atoms.size(); k++) {
      int e = atoms.get(k);
      Integer j = position.get(trail.id(proofTrail.variable(e)));
      if (j != null) {
        String atom = proofAtom(e, atoms.slack(k));
        int v = proofTrail.value(e);
        dom[j] =
            switch (proofTrail.kind(e)) {
              case AtomicTrail.GE -> dom[j].intersect(v - atoms.slack(k), dom[j].max());
              case AtomicTrail.LE -> dom[j].intersect(dom[j].min(), v + atoms.slack(k));
              default -> dom[j].subtract(v);
            };
        hole |= proofTrail.kind(e) == AtomicTrail.NE;
        if (!"1".equals(atom)) {
          literals[j].append(" 1 ").append(atom.startsWith("~") ? atom.substring(1) : "~" + atom);
        }
      }
    }
    if (entry >= 0) {
      Integer j = position.get(trail.id(proofTrail.variable(entry)));
      if (j != null) {
        int v = proofTrail.value(entry);
        dom[j] =
            switch (proofTrail.kind(entry)) {
              case AtomicTrail.GE -> dom[j].intersect(dom[j].min(), v - 1);
              case AtomicTrail.LE -> dom[j].intersect(v + 1, dom[j].max());
              default -> dom[j].intersect(v, v);
            };
        literals[j].append(" 1 ").append(proofAtom(entry, 0));
      }
    }
    return hole;
  }

  /**
   * Writes the bounds that a linear constraint implies under the hypotheses of a clause, when a
   * hypothesis removes a value inside the bounds. Unit propagation over the order literals of a
   * linear line derives a bound, but not the bound past a removed value: the clause "hypotheses
   * imply x &gt;= v" is a rup step, and the one with v moved past the removed values after it.
   *
   * @param c the constraint
   * @param atoms the atoms of the reason, from position from
   * @param from the first atom of the reason
   * @param entry the entry explained, or -1 for a failure
   */
  private void proofLinearBounds(Constraint c, EntryList atoms, int from, int entry) {
    if (proofStarted && c instanceof Binpacking b) {
      proofBinLoads(b, atoms, from, entry);
    }
    if (proofStarted && c.getClass() == ConditionalSelect.class) {
      proofSelectedBranches((ConditionalSelect) c, atoms, from, entry);
      return;
    }
    if (proofStarted && c instanceof AbstractReifiedConstraint r) {
      proofReifiedBounds(r, atoms, from, entry);
      return;
    }
    if (proofStarted && c instanceof ChannelOrder channel) {
      // each item is a reified bound of x, whose bound past a hole of x unit propagation misses
      // (b <=> x > -1 and b <=> x <= 0 fail under b when 0 is a hole)
      List<Constraint> items = channel.reifications();
      for (Constraint item : items) {
        proofOrderItem((AbstractReifiedConstraint) item, atoms, from, entry);
      }
      for (Constraint item : items) {
        proofReifiedBounds((AbstractReifiedConstraint) item, atoms, from, entry);
      }
      return;
    }
    if (proofStarted && c.getClass() == Count.class) {
      proofCountBounds((Count) c, atoms, from, entry);
      return;
    }
    LinearForm f = proofStarted ? OpbEncoder.form(c) : null;
    if (f == null && proofStarted && c instanceof Knapsack k) {
      f = proofKnapsackRow(k);
    }
    if (f == null && proofStarted && c.getClass() == IncreasingSum.class) {
      // the sum's row, which a hole of the sum hides from unit propagation, over the bounds that
      // unit propagation derives along the order clauses of the chain
      IncreasingSum increasing = (IncreasingSum) c;
      proofLinearBounds(increasing.sumRow(), atoms, from, entry, "", increasing);
      return;
    }
    proofLinearBounds(f, atoms, from, entry, "");
  }

  /**
   * Writes the order literal of an item b &lt;=&gt; x &lt;= t (or x &gt; t) of a channel under b,
   * and its negation under not b, when b is in the reason. The model states the item as a sum of
   * the order literals of x under b, and unit propagation does not join two such sums under the
   * same b (b &lt;=&gt; x &gt; 1 and b &lt;=&gt; x &lt;= 1 fail under b, but x &gt;= 3 sums do not
   * meet x &lt;= 2 ones); over the order literal itself it does.
   */
  private void proofOrderItem(
      AbstractReifiedConstraint item, EntryList atoms, int from, int entry) {
    LinearForm f = OpbEncoder.form(item.c);
    if (f == null || f.vars().length != 1 || Math.abs(f.weights()[0]) != 1) {
      return;
    }
    int b = trail.id(item.b);
    boolean cited = entry >= 0 && trail.id(proofTrail.variable(entry)) == b;
    for (int k = from; k < atoms.size() && !cited; k++) {
      cited = trail.id(proofTrail.variable(atoms.get(k))) == b;
    }
    IntDomain bRoot = proofDomains[b];
    if (!cited && !bRoot.singleton()) {
      return;
    }
    // the row as x >= v (w x >= c, or w x <= c with w = -1) or x <= v
    long w = f.weights()[0];
    boolean atLeast = f.relation() == LinearForm.GE ? w > 0 : w < 0;
    long v = f.c() * w;
    int x = trail.id(f.vars()[0]);
    String holds = proofBound(x, atLeast, v);
    String fails = proofBound(x, !atLeast, atLeast ? v - 1 : v + 1);
    String one = OpbEncoder.ge(b, 1);
    if (bRoot.max() >= 1) {
      proofGuarded(bRoot.singleton() ? "" : one, holds);
    }
    if (bRoot.min() <= 0 && item instanceof Reified) {
      proofGuarded(bRoot.singleton() ? "" : OpbEncoder.negate(one), fails);
    }
  }

  /** Returns the literal x &gt;= v (or x &lt;= v) over the root domain of x: "1" or "0" past it. */
  private String proofBound(int x, boolean atLeast, long v) {
    IntDomain d = proofDomains[x];
    if (atLeast ? v <= d.min() : v >= d.max()) {
      return "1";
    }
    if (atLeast ? v > d.max() : v < d.min()) {
      return "0";
    }
    String order = OpbEncoder.ge(x, (int) (atLeast ? v : v + 1));
    return atLeast ? order : OpbEncoder.negate(order);
  }

  /** Writes the rup step "guard implies literal" (guard empty for none), unless it is true. */
  private void proofGuarded(String guard, String literal) {
    if ("1".equals(literal) || guard.isEmpty() && "0".equals(literal)) {
      return;
    }
    StringBuilder s = new StringBuilder("rup");
    if (!guard.isEmpty()) {
      s.append(" 1 ").append(OpbEncoder.negate(guard));
    }
    if (!"0".equals(literal)) {
      s.append(" 1 ").append(literal);
    }
    proof.lemma(s.append(CLAUSE_END));
  }

  /**
   * Writes, for a reason or a failure of a conditional select on y, the clause widened by "branch i
   * is not selected" (its condition false or one before it true), branch by branch. Under the
   * hypotheses a branch can be excluded only by a hole of it (y in 1..2 and a branch in {0, 3}),
   * which unit propagation over the guarded equality y = x[i] sees once the branch is selected but
   * does not try; with these lemmas, the clause follows from "some branch is selected".
   */
  private void proofSelectedBranches(ConditionalSelect c, EntryList atoms, int from, int entry) {
    if (entry >= 0) {
      IntVar v = proofTrail.variable(entry);
      if (v != c.result() && !Arrays.asList(c.conditions()).contains(v)) {
        // a branch equal to y, explained by the selected branch alone
        return;
      }
    }
    Set<String> literals = new LinkedHashSet<>();
    if (entry >= 0) {
      String atom = proofAtom(entry, 0);
      if ("1".equals(atom)) {
        return;
      }
      literals.add(atom);
    }
    for (int k = from; k < atoms.size(); k++) {
      String r = proofAtom(atoms.get(k), atoms.slack(k));
      if (!"1".equals(r)) {
        literals.add(OpbEncoder.negate(r));
      }
    }
    for (IntVar condition : c.conditions()) {
      int id = trail.id(condition);
      if (proofDomains[id].max() < 1) {
        continue;
      }
      if (proofDomains[id].min() >= 1) {
        // the branches after it are never selected
        return;
      }
      String selected = OpbEncoder.ge(id, 1);
      if (!literals.contains(selected)) {
        StringBuilder s = new StringBuilder("rup");
        for (String l : literals) {
          s.append(" 1 ").append(l);
        }
        proof.lemma(s.append(" 1 ").append(OpbEncoder.negate(selected)).append(CLAUSE_END));
      }
      literals.add(selected);
    }
  }

  /**
   * Writes the bounds of a reified linear constraint b &lt;=&gt; row under b: when the reason sets
   * b to 0 (the row fails under the hypotheses and b) or holds b = 1 (the row prunes), the bounds
   * of the row are lemmas guarded by b, as for the row alone ({@code b <=> -3 x = -4} sets b to 0,
   * and unit propagation over three times the order literals of x does not round). For a {@link
   * Reified} the same holds for the negated row under not b.
   */
  private void proofReifiedBounds(
      AbstractReifiedConstraint r, EntryList atoms, int from, int entry) {
    LinearForm f = proofRow(r.c);
    if (f == null) {
      return;
    }
    int b = trail.id(r.b);
    // the kind of a bound of b that enforces the row: b >= 1, or b <= 0 for b = 0 => row
    int enforcing = r instanceof ImpliesNot ? AtomicTrail.LE : AtomicTrail.GE;
    boolean equivalence = r instanceof Reified;
    if (entry >= 0
        && trail.id(proofTrail.variable(entry)) == b
        && (proofTrail.kind(entry) != enforcing || equivalence)) {
      // the clause "hypotheses imply b is released" is the row's failure under the enforcing b,
      // and "hypotheses imply b enforces" that of its negation under the other value
      boolean released = proofTrail.kind(entry) != enforcing;
      proofLinearBounds(released ? f : f.negated(), atoms, from, -1, " 1 " + proofAtom(entry, 0));
      return;
    }
    for (int k = from; k < atoms.size(); k++) {
      int e = atoms.get(k);
      if (trail.id(proofTrail.variable(e)) == b
          && (proofTrail.kind(e) == enforcing || equivalence)) {
        // the enforcing b holds the row and the other value its negation (x != 4 under b is
        // x = 4 under not b)
        String atom = proofAtom(e, atoms.slack(k));
        String guard = "1".equals(atom) ? "" : " 1 " + OpbEncoder.negate(atom);
        proofLinearBounds(
            proofTrail.kind(e) == enforcing ? f : f.negated(), atoms, from, entry, guard);
        return;
      }
    }
    // b fixed at the root is not among the hypotheses: the row, or its negation, holds under b's
    // root literal (b <=> 2 x + 2 y - z != 5 with b = 0 at the root)
    int on = r instanceof ImpliesNot ? 0 : 1;
    if (r.b.singleton() && (r.b.value() == on || equivalence)) {
      boolean one = r.b.value() == 1;
      // b = 1 is the clause literal b < 1, b = 0 the literal b >= 1
      String literal = one ? OpbEncoder.negate(OpbEncoder.ge(b, 1)) : OpbEncoder.ge(b, 1);
      String guard = proofDomains[b].singleton() ? "" : " 1 " + literal;
      proofLinearBounds(r.b.value() == on ? f : f.negated(), atoms, from, entry, guard);
    }
  }

  /**
   * Returns the row of a primitive constraint as the model states it, through negations (b
   * &lt;=&gt; not (2 x + 2 y - z != 2) is the row 2 x + 2 y - z = 2), or null.
   */
  private static LinearForm proofRow(PrimitiveConstraint c) {
    if (c instanceof Not n && n.getClass() == Not.class) {
      LinearForm f = proofRow(n.negatedConstraint());
      return f == null ? null : f.negated();
    }
    return OpbEncoder.form(c);
  }

  /**
   * Writes the row of a knapsack reason, b times the profit equality less a times the weight
   * equality ({@link Knapsack#explanationRatio}), by pol steps over the model's lines, and returns
   * it; null when the reason is not one of a row.
   */
  private LinearForm proofKnapsackRow(Knapsack k) {
    long[] ratio = k.explanationRatio();
    List<OpbEncoder.EqualityLine> lines = proofAllEqualities.get(k);
    if (ratio == null || lines == null || lines.size() != 2) {
      return null;
    }
    long a = ratio[0];
    long b = ratio[1];
    // lines: sum(w q) - capacity >= 0 (id), <= 0 (id + 1); the same for the profit
    long weight = lines.get(0).id();
    long profit = lines.get(1).id();
    if (a == 0) {
      return lines.get(1).form();
    }
    if (b == 0) {
      return lines.get(0).form();
    }
    // b * profit - a * weight >= 0 and <= 0
    proof.pol(profit + " " + b + " * " + (weight + 1) + " " + a + " * +");
    proof.pol((profit + 1) + " " + b + " * " + weight + " " + a + " * +");
    LinearForm[] rows = k.rows();
    int n = rows[0].vars().length;
    IntVar[] localVars = new IntVar[n + 1];
    long[] w = new long[n + 1];
    for (int i = 0; i < n - 1; i++) {
      localVars[i] = rows[0].vars()[i];
      w[i] = b * rows[1].weights()[i] - a * rows[0].weights()[i];
    }
    localVars[n - 1] = rows[0].vars()[n - 1];
    w[n - 1] = a;
    localVars[n] = rows[1].vars()[n - 1];
    w[n] = -b;
    return new LinearForm(localVars, w, 0, LinearForm.EQ);
  }

  private void proofLinearBounds(LinearForm f, EntryList atoms, int from, int entry) {
    proofLinearBounds(f, atoms, from, entry, "");
  }

  /**
   * Writes the bounds of a row under the hypotheses of a clause, as above; guard is added to every
   * lemma (the literal of a reification's b, or empty).
   */
  private void proofLinearBounds(LinearForm f, EntryList atoms, int from, int entry, String guard) {
    proofLinearBounds(f, atoms, from, entry, guard, null);
  }

  /**
   * Writes the bounds of a row under the hypotheses of a clause, as above, with the domains of the
   * chain x_1 &lt;= x_2 &lt;= ... (or &lt;) of an increasing sum tightened as unit propagation over
   * its order clauses tightens them, or chain null.
   */
  private void proofLinearBounds(
      LinearForm f, EntryList atoms, int from, int entry, String guard, IncreasingSum chain) {
    if (f == null || f.relation() == LinearForm.NE) {
      return;
    }
    // a variable in two terms (sum([x, y], x)) is one term with the weights added
    int[] variables = new int[f.vars().length];
    long[] w = new long[f.vars().length];
    Map<Integer, Integer> position = new HashMap<>();
    int n = 0;
    for (int j = 0; j < f.vars().length; j++) {
      int id = trail.id(f.vars()[j]);
      Integer at = position.putIfAbsent(id, n);
      if (at == null) {
        variables[n] = id;
        w[n++] = f.weights()[j];
      } else {
        w[at] += f.weights()[j];
      }
    }
    variables = Arrays.copyOf(variables, n);
    w = Arrays.copyOf(w, n);
    IntDomain[] dom = new IntDomain[n];
    StringBuilder[] literals = new StringBuilder[n];
    boolean rounds = false;
    for (long weight : w) {
      // unit propagation over weight times the order literals does not round a bound
      rounds |= Math.abs(weight) > 1;
    }
    if (!hypotheses(position, variables, atoms, from, entry, dom, literals)
        && !rounds
        && chain == null) {
      return;
    }
    if (chain != null) {
      tightenChain(chain, position, dom);
    }
    StringBuilder clause = new StringBuilder(guard);
    for (StringBuilder l : literals) {
      clause.append(l);
    }
    if (!proofRowBounds(f, variables, w, dom, clause)) {
      proofRowSplit(f, variables, w, dom, clause, PROOF_SPLIT_LEAVES);
    }
  }

  /**
   * Tightens the domains of the chain of an increasing sum along its order: x_i &gt;= min x_(i-1) +
   * step forwards and x_(i-1) &lt;= max x_i - step backwards. Leaves the domains as they were when
   * the chain empties one, as a variable repeated in a strict chain does.
   */
  private void tightenChain(IncreasingSum chain, Map<Integer, Integer> position, IntDomain[] dom) {
    IntVar[] x = chain.chain();
    int step = chain.step();
    int[] at = new int[x.length];
    for (int i = 0; i < x.length; i++) {
      at[i] = position.get(trail.id(x[i]));
    }
    IntDomain[] tight = dom.clone();
    for (int i = 1; i < x.length; i++) {
      IntDomain previous = tight[at[i - 1]];
      if (previous.isEmpty()) {
        return;
      }
      tight[at[i]] = tight[at[i]].intersect(previous.min() + step, IntDomain.MAX_INT);
    }
    for (int i = x.length - 1; i > 0; i--) {
      IntDomain next = tight[at[i]];
      if (next.isEmpty()) {
        return;
      }
      tight[at[i - 1]] = tight[at[i - 1]].intersect(IntDomain.MIN_INT, next.max() - step);
    }
    for (IntDomain d : tight) {
      if (d.isEmpty()) {
        return;
      }
    }
    System.arraycopy(tight, 0, dom, 0, dom.length);
  }

  // the most cases a row's bounds are split into, for a domain consistent row (LinearIntDom)
  private static final int PROOF_SPLIT_LEAVES = 64;

  /**
   * Splits a row that its bounds do not refute on the values of its smallest domain, and writes the
   * bounds of each case with the negated value literal added to the clause: a domain consistent row
   * is refuted by values, not by bounds (3 x + 3 y - 2 z = 1 with z in {0, 3} has no solution,
   * since 1 + 2 z is not a multiple of 3, while its bounds hold). Each case's clause, and then the
   * clause, follows by unit propagation once every case is refuted.
   *
   * @return whether every case was refuted
   */
  private boolean proofRowSplit(
      LinearForm f, int[] variables, long[] w, IntDomain[] dom, CharSequence clause, int leaves) {
    int pick = -1;
    for (int k = 0; k < dom.length; k++) {
      if (w[k] != 0
          && dom[k].getSize() > 1
          && (pick < 0 || dom[k].getSize() < dom[pick].getSize())) {
        pick = k;
      }
    }
    if (pick < 0 || dom[pick].getSize() > leaves) {
      return false;
    }
    int cases = dom[pick].getSize();
    for (ValueEnumeration e = dom[pick].valueEnumeration(); e.hasMoreElements(); ) {
      int v = e.nextElement();
      IntDomain[] fixed = dom.clone();
      fixed[pick] = new IntervalDomain(v, v);
      StringBuilder caseClause = new StringBuilder(clause);
      if (proofDomains[variables[pick]].contains(v) && !proofDomains[variables[pick]].singleton()) {
        caseClause.append(" 1 ~").append(OpbEncoder.eq(variables[pick], v));
      }
      if (!proofRowBounds(f, variables, w, fixed, caseClause)
          && !proofRowSplit(f, variables, w, fixed, caseClause, leaves / cases)) {
        return false;
      }
      proof.lemma("rup" + caseClause + CLAUSE_END);
    }
    return true;
  }

  /**
   * Writes the bounds of a row over dom as lemmas with clause, until a fixpoint.
   *
   * @return whether the bounds refute the row
   */
  private boolean proofRowBounds(
      LinearForm f, int[] variables, long[] w, IntDomain[] dom, CharSequence clause) {
    int n = variables.length;
    int changed = 1;
    for (int round = 0; changed > 0 && round < 4 * n; round++) {
      changed = 0;
      for (int k = 0; k < n; k++) {
        if (w[k] == 0) {
          continue;
        }
        // the bounds of w[k] * x[k] that the other terms leave, for sum <= c and sum >= c
        long smallest = 0;
        long largest = 0;
        for (int j = 0; j < n; j++) {
          if (j != k) {
            smallest += Math.min(w[j] * dom[j].min(), w[j] * dom[j].max());
            largest += Math.max(w[j] * dom[j].min(), w[j] * dom[j].max());
          }
        }
        long lo = Long.MIN_VALUE;
        long hi = Long.MAX_VALUE;
        if (f.relation() != LinearForm.GE) {
          // w x <= c - smallest
          long r = f.c() - smallest;
          if (w[k] > 0) {
            hi = Math.floorDiv(r, w[k]);
          } else {
            lo = -Math.floorDiv(r, -w[k]);
          }
        }
        if (f.relation() != LinearForm.LE) {
          // w x >= c - largest
          long r = f.c() - largest;
          if (w[k] > 0) {
            lo = Math.max(lo, -Math.floorDiv(-r, w[k]));
          } else {
            hi = Math.min(hi, Math.floorDiv(-r, -w[k]));
          }
        }
        IntDomain d = dom[k];
        if (lo > d.min()) {
          changed += proofBound(variables[k], clause, (int) Math.min(lo, d.max() + 1L), true);
        }
        if (hi < d.max()) {
          changed += proofBound(variables[k], clause, (int) Math.max(hi, d.min() - 1L), false);
        }
        long newMin = Math.max(lo, d.min());
        long newMax = Math.min(hi, d.max());
        // 2 x = 5 leaves x in [3, 2]: the bounds written above refute the row
        if (newMin > newMax) {
          return true;
        }
        dom[k] = d.intersect((int) newMin, (int) newMax);
        if (dom[k].isEmpty()) {
          return true;
        }
        if (dom[k].min() > Math.max(lo, d.min())) {
          proofBound(variables[k], clause, dom[k].min(), true);
        }
        if (dom[k].max() < Math.min(hi, d.max())) {
          proofBound(variables[k], clause, dom[k].max(), false);
        }
      }
    }
    return false;
  }

  /**
   * Writes the bounds of the loads of a bin packing under the hypotheses of a clause, when a load
   * has a removed value inside its bounds: the load of a bin is at least the weight of the items
   * packed in it and at most that of the items that can be in it (its line sum w_i [x_i = b] - load
   * = 0, {@link Binpacking#encode}), and the loads sum to the weight of all items. A rup step
   * derives a bound from these lines when its negation contradicts them, but not one past a removed
   * value, nor the bounds that follow from it: each bound of the fixpoint is a lemma under the
   * clause, the one at the weight and then the one past the removed values (steelmillslab).
   */
  private void proofBinLoads(Binpacking b, EntryList atoms, int from, int entry) {
    IntVar[] bins = b.binVariables();
    int[] weights = b.itemWeights();
    IntVar[] loads = b.loads();
    List<Integer> ids = new ArrayList<>();
    Map<Integer, Integer> position = new HashMap<>();
    int[] itemPosition = new int[bins.length];
    for (int k = 0; k < bins.length; k++) {
      int i = trail.id(bins[k]);
      Integer j = position.get(i);
      if (j == null) {
        j = ids.size();
        position.put(i, j);
        ids.add(i);
      }
      itemPosition[k] = j;
    }
    int[] loadPosition = new int[loads.length];
    for (int l = 0; l < loads.length; l++) {
      int i = trail.id(loads[l]);
      if (position.containsKey(i)) {
        return; // a load that is also a bin
      }
      loadPosition[l] = ids.size();
      position.put(i, ids.size());
      ids.add(i);
    }
    int[] variables = ids.stream().mapToInt(Integer::intValue).toArray();
    IntDomain[] dom = new IntDomain[variables.length];
    StringBuilder[] literals = new StringBuilder[variables.length];
    hypotheses(position, variables, atoms, from, entry, dom, literals);
    // only a load with a removed value inside its bounds, at the root or under the hypotheses,
    // stops unit propagation
    boolean hole = false;
    for (int p : loadPosition) {
      hole |= !dom[p].isEmpty() && dom[p].getSize() < (long) dom[p].max() - dom[p].min() + 1;
    }
    if (!hole) {
      return;
    }
    StringBuilder clause = new StringBuilder();
    for (StringBuilder l : literals) {
      clause.append(l);
    }
    long all = 0;
    for (int w : weights) {
      all += w;
    }
    // the rows of the bins and the sum of the loads to a fixpoint, as unit propagation over the
    // lines with the lemmas goes
    boolean changed = true;
    for (int round = 0; changed && round < 4 * (loads.length + bins.length); round++) {
      changed = false;
      for (int l = 0; l < loads.length; l++) {
        int bin = b.minBin() + l;
        long packed = 0;
        long possible = 0;
        for (int k = 0; k < bins.length; k++) {
          IntDomain d = dom[itemPosition[k]];
          if (d.contains(bin)) {
            possible += weights[k];
            if (d.singleton()) {
              packed += weights[k];
            }
          }
        }
        int p = loadPosition[l];
        IntDomain before = dom[p];
        if (!proofTighten(variables[p], dom, p, packed, possible, clause)) {
          return;
        }
        changed |= dom[p] != before;
        // the items that overload the bin or that it needs
        for (int k = 0; k < bins.length; k++) {
          int q = itemPosition[k];
          IntDomain d = dom[q];
          if (!d.contains(bin) || d.singleton()) {
            continue;
          }
          if (packed + weights[k] > dom[p].max()) {
            dom[q] = d.subtract(bin);
            changed = true;
          } else if (possible - weights[k] < dom[p].min()) {
            dom[q] = d.intersect(bin, bin);
            changed = true;
          }
          if (dom[q].isEmpty()) {
            return;
          }
        }
      }
      long sumMin = 0;
      long sumMax = 0;
      for (int l = 0; l < loads.length; l++) {
        sumMin += dom[loadPosition[l]].min();
        sumMax += dom[loadPosition[l]].max();
      }
      for (int l = 0; l < loads.length; l++) {
        int p = loadPosition[l];
        IntDomain before = dom[p];
        long lo = all - (sumMax - before.max());
        long hi = all - (sumMin - before.min());
        if (!proofTighten(variables[p], dom, p, lo, hi, clause)) {
          return;
        }
        if (dom[p] != before) {
          changed = true;
          sumMin += dom[p].min() - before.min();
          sumMax += dom[p].max() - before.max();
        }
      }
    }
  }

  /**
   * Restricts dom[p], the domain of variable i, to lo..hi, writing the bound lemmas under the
   * clause: each new bound, then the one past the removed values next to it. Returns false when the
   * domain is empty.
   */
  private boolean proofTighten(
      int i, IntDomain[] dom, int p, long lo, long hi, CharSequence clause) {
    IntDomain d = dom[p];
    if (lo > d.min()) {
      if (lo > d.max()) {
        return false;
      }
      proofBound(i, clause, (int) lo, true);
      if (!d.contains((int) lo)) {
        proofBound(i, clause, (int) Math.min(nextValue(d, (int) lo), hi + 1), true);
      }
    }
    if (hi < d.max()) {
      if (hi < d.min()) {
        return false;
      }
      proofBound(i, clause, (int) hi, false);
      if (!d.contains((int) hi)) {
        proofBound(i, clause, (int) Math.max(previousValue(d, (int) hi), lo - 1), false);
      }
    }
    if (lo > d.min() || hi < d.max()) {
      dom[p] = d.intersect((int) Math.max(lo, d.min()), (int) Math.min(hi, d.max()));
    }
    return !dom[p].isEmpty();
  }

  // the smallest value of d above v, or d.max() + 1
  private static int nextValue(IntDomain d, int v) {
    return v >= d.max() ? d.max() + 1 : d.nextValue(v);
  }

  // the largest value of d below v, or d.min() - 1
  private static int previousValue(IntDomain d, int v) {
    return v <= d.min() ? d.min() - 1 : d.previousValue(v);
  }

  // writes "clause or x >= v" (or x <= v); returns 1, or 0 when the bound is outside the root
  private int proofBound(int i, CharSequence clause, int v, boolean lower) {
    IntDomain d = proofDomains[i];
    if (lower ? v <= d.min() || v > d.max() : v >= d.max() || v < d.min()) {
      return 0;
    }
    String bound = lower ? OpbEncoder.ge(i, v) : "~" + OpbEncoder.ge(i, v + 1);
    proof.lemma(RUP_ONE + bound + clause + CLAUSE_END);
    return 1;
  }

  /** The OPB literal of a trail entry's atom weakened by slack, or "1" when the root has it. */
  private String proofAtom(int entry, int slack) {
    int i = trail.id(proofTrail.variable(entry));
    long v = proofTrail.value(entry);
    return switch (proofTrail.kind(entry)) {
      case AtomicTrail.GE ->
          v - slack <= proofDomains[i].min() ? "1" : OpbEncoder.ge(i, (int) (v - slack));
      case AtomicTrail.LE ->
          v + slack >= proofDomains[i].max() ? "1" : "~" + OpbEncoder.ge(i, (int) (v + slack + 1));
      default -> proofDomains[i].contains((int) v) ? "~" + OpbEncoder.eq(i, (int) v) : "1";
    };
  }

  /** Logs a solution of the store's domains: the order literals true in it. */
  private void logSolution() {
    List<String> lits = new ArrayList<>();
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] == null || root[i].singleton()) {
        continue;
      }
      int value = solution[i];
      for (long vLong = (long) rootMin[i] + 1; vLong <= rootMax[i]; vLong++) {
        int v = (int) vLong;
        lits.add(v <= value ? OpbEncoder.ge(i, v) : "~" + OpbEncoder.ge(i, v));
      }
    }
    proof.solution(lits, objective >= 0);
  }

  /** Writes the conclusion of a search and closes the proof. */
  private void finishProof(int result, boolean optimising) {
    if (proof == null) {
      return;
    }
    startProof();
    if (rootRefuted || clauseFailedAtRoot) {
      // unit propagation over the derived units and the failed constraint gives the contradiction
      if (optimising) {
        proof.concludeBounds("INF", "INF");
      } else {
        proof.concludeUnsatisfiable();
      }
    } else if (optimising && !rootFailed && result == CdclSolver.UNKNOWN) {
      concludeLowerBound();
    } else if (rootFailed || result == CdclSolver.UNKNOWN) {
      proof.concludeNothing();
    } else if (!optimising) {
      if (result == CdclSolver.SAT) {
        proof.concludeSatisfiable();
      } else {
        proof.concludeUnsatisfiable();
      }
    } else if (best == null) {
      proof.concludeBounds("INF", "INF");
    } else {
      String value = Integer.toString(best[objective]);
      proof.concludeBounds(value, value);
    }
    try {
      proof.close();
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
  }

  /**
   * Concludes the bounds a search stopped by a limit proved: the best solution, and the lower bound
   * of the core-guided phase or of the root, stated over the objective's order literals; unit
   * propagation derives it from the clause that the objective is at least that bound.
   */
  private void concludeLowerBound() {
    IntDomain d = proofModelDomains == null ? null : proofModelDomains[objective];
    long lower = rootMin[objective];
    if (coreSearch != null) {
      lower = Math.max(lower, coreSearch.lowerBound);
    }
    String upper = best == null ? null : Integer.toString(best[objective]);
    boolean reached = best != null && best[objective] <= lower;
    if (d == null || d.singleton() || lower <= d.min()) {
      if (reached && d != null) {
        // a solution at the least value of the objective: its improving constraint is false
        proof.concludeBounds(upper, upper);
      } else {
        proof.concludeNothing();
      }
      return;
    }
    StringBuilder s = new StringBuilder("rup");
    for (long vLong = (long) d.min() + 1; vLong <= d.max(); vLong++) {
      int v = (int) vLong;
      s.append(" 1 ").append(OpbEncoder.ge(objective, v));
    }
    long id = proof.lemma(s.append(" >= ").append(lower - d.min()).append(" ;\n"));
    // with a solution at the bound, the improving constraint and the bound contradict each other
    proof.concludeBounds(reached ? upper : lower + " : " + id, upper);
  }

  // ------------------------------------------------------------------------------- literals

  private int newLiteral(int i, int kind, int value) {
    int d;
    if (numFree > 0) {
      d = free[--numFree];
      sat.reuse(d);
    } else {
      d = sat.newVariables(1);
      sat.observe(d);
    }
    if (d >= litVar.length) {
      int n = 2 * d;
      litVar = Arrays.copyOf(litVar, n);
      litKind = Arrays.copyOf(litKind, n);
      litValue = Arrays.copyOf(litValue, n);
    }
    if (d >= transientLit.length) {
      transientLit = Arrays.copyOf(transientLit, 2 * d);
    }
    if (d < unlinkedEq.length) {
      unlinkedEq[d] = false;
    }
    if (d < decisionEq.length) {
      decisionEq[d] = false;
    }
    if (d < atomUse.length) {
      atomUse[d] = 0;
    }
    litVar[d] = i;
    litKind[d] = (byte) kind;
    litValue[d] = value;
    if (tieRank != null) {
      sat.setTieKey(d, literalTieKey(d));
    }
    if (RucopTrace.LITERALS) {
      RucopTrace.line("%% LIT " + d + " " + vars[i].id() + " " + kind + " " + value);
    }
    return d;
  }

  /** A new solver variable that is not an atom, such as an output of a cardinality encoding. */
  int newAuxiliary() {
    int d = sat.newVariables(1);
    auxiliaryVariables++;
    if (d >= litVar.length) {
      int n = 2 * d;
      litVar = Arrays.copyOf(litVar, n);
      litKind = Arrays.copyOf(litKind, n);
      litValue = Arrays.copyOf(litValue, n);
    }
    litVar[d] = -1;
    if (tieRank != null) {
      sat.setTieKey(d, literalTieKey(d));
    }
    return d;
  }

  /**
   * The literal map of a variable in one of {@link #ge}, {@link #eq} and {@link #linked}, made at
   * its first literal: most variables never get literals of some kind, and a map of each kind for
   * every variable from the start took 210 MB of XCSP 2022 RoomMate-sr0700 (1.46 million
   * variables), three quarters of them never used.
   */
  private LiteralMap own(LiteralMap[] maps, int i) {
    LiteralMap m = maps[i];
    if (m == LiteralMap.NO_LITERALS) {
      m = new LiteralMap(rootMin[i], rootMax[i]);
      maps[i] = m;
    }
    return m;
  }

  /** The variable of [x >= v] for v in (root min, root max], created when missing, linked. */
  private int geVar(int i, int v) {
    int d = ge[i].get(v);
    if (d != LiteralMap.NONE) {
      if (transientLit[d]) {
        link(i, v, d);
      }
      return d;
    }
    int lit = newLiteral(i, GE_KIND, v);
    own(ge, i).put(v, lit);
    link(i, v, lit);
    return lit;
  }

  /**
   * Links [x >= v] to its linked neighbours by binary clauses, and pushes it when the domain
   * already decides it, since no clause may imply it yet.
   */
  private void link(int i, int v, int lit) {
    transientLit[lit] = false;
    boundLiterals++;
    if (i >= linkedCount.length) {
      linkedCount = Arrays.copyOf(linkedCount, Math.max(i + 1, 2 * linkedCount.length));
    }
    linkedCount[i]++;
    int below = linked[i].lower(v);
    int above = linked[i].higher(v);
    if (below != LiteralMap.NONE) {
      structural.add(new int[] {-lit, below}); // [x >= v] -> [x >= below]
    }
    if (above != LiteralMap.NONE) {
      structural.add(new int[] {-above, lit}); // [x >= above] -> [x >= v]
    }
    own(linked, i).put(v, lit);
    if (!RELEASE || sat.value(lit) != 0) {
      return;
    }
    int e = trail.earliestLowerBound(vars[i], v, pushed);
    int implied = lit;
    if (e < 0 || e >= pushed) {
      e = trail.earliestUpperBound(vars[i], v - 1L, pushed);
      implied = -lit;
    }
    if (e >= 0 && e < pushed) {
      addImplied(implied, e);
    }
  }

  // a literal that the domains imply by a pushed entry, to push before the next atom
  private void addImplied(int lit, int entry) {
    if (numImplied == impliedLits.length) {
      impliedLits = Arrays.copyOf(impliedLits, 2 * numImplied);
      impliedEntries = Arrays.copyOf(impliedEntries, 2 * numImplied);
    }
    impliedLits[numImplied] = lit;
    impliedEntries[numImplied++] = entry;
  }

  /**
   * The variable of [x >= v] for a trail entry: an existing one, or a transient one, which is not
   * linked; the caller pushes the nearest linked literal it implies.
   */
  private int geEntryVar(int i, int v) {
    int d = ge[i].get(v);
    if (d != LiteralMap.NONE) {
      return d;
    }
    if (!RELEASE || sat.hasProof()) {
      return geVar(i, v);
    }
    int lit = newLiteral(i, GE_KIND, v);
    own(ge, i).put(v, lit);
    addTransient(lit);
    return lit;
  }

  private void addTransient(int lit) {
    transientLit[lit] = true;
    transientLiterals++;
    if (numTransients == transients.length) {
      transients = Arrays.copyOf(transients, 2 * numTransients);
      transientLevel = Arrays.copyOf(transientLevel, 2 * numTransients);
    }
    transients[numTransients] = lit;
    transientLevel[numTransients++] = sat.decisionLevel();
  }

  /**
   * Links a transient literal that now occurs in a clause. A transient [x = v] is linked at the
   * next {@link #externalClause}, and not at all once it is fixed at level 0, where its links to [x
   * >= v] and [x >= v + 1] hold and the domain has lost or kept v anyway: a refuted decision on an
   * interior value is a learnt unit, and linking it made two bound literals for each one. The chain
   * of a variable then grew by one at every conflict, and each later decision on the variable ran
   * down all of it (indomain_median on w = 5000 * a + b: quadratic).
   */
  private void keep(int lit) {
    int d = Math.abs(lit);
    if (d >= transientLit.length) {
      return;
    }
    if (transientLit[d] && litKind[d] == EQ_KIND && !sat.hasProof()) {
      transientLit[d] = false;
      if (d >= unlinkedEq.length) {
        unlinkedEq = Arrays.copyOf(unlinkedEq, Math.max(d + 1, 2 * unlinkedEq.length));
      }
      unlinkedEq[d] = true;
      if (numUnlinked == unlinked.length) {
        unlinked = Arrays.copyOf(unlinked, 2 * numUnlinked);
      }
      unlinked[numUnlinked++] = d;
    } else if (transientLit[d] || needsLink(d)) {
      if (litKind[d] == EQ_KIND) {
        linkEq(litVar[d], litValue[d], d);
      } else {
        link(litVar[d], litValue[d], d);
      }
    }
  }

  // links the literals keep left unlinked, unless fixed at level 0
  private void linkKept() {
    for (int k = 0; k < numUnlinked; k++) {
      int d = unlinked[k];
      if (needsLink(d)) {
        linkEq(litVar[d], litValue[d], d);
      }
    }
    numUnlinked = 0;
  }

  // whether a literal that keep left unlinked is to be linked: not while fixed at level 0
  private boolean needsLink(int d) {
    return d < unlinkedEq.length && unlinkedEq[d] && (sat.value(d) == 0 || sat.levelOf(d) > 0);
  }

  /** Releases the transient literals created above a level, now unassigned. */
  private void release(int level) {
    while (numTransients > 0 && transientLevel[numTransients - 1] > level) {
      int d = transients[--numTransients];
      if (!transientLit[d]) {
        continue;
      }
      transientLit[d] = false;
      (litKind[d] == EQ_KIND ? eq : ge)[litVar[d]].remove(litValue[d]);
      sat.retire(d);
      if (numFree == free.length) {
        free = Arrays.copyOf(free, 2 * numFree);
      }
      free[numFree++] = d;
      literalsReleased++;
    }
  }

  /**
   * The nearest linked literal the atom of an entry implies when the entry's own literal is
   * transient, or 0.
   */
  private int linkedNeighbour(int entry, int lit) {
    if (!transientLit[Math.abs(lit)] || trail.kind(entry) == AtomicTrail.NE) {
      return 0;
    }
    int i = trail.id(trail.variable(entry));
    int v = trail.value(entry);
    if (trail.kind(entry) == AtomicTrail.GE) {
      int below = linked[i].lower(v);
      return below == LiteralMap.NONE ? 0 : below;
    }
    int above = linked[i].higher(v + 1);
    return above == LiteralMap.NONE ? 0 : -above;
  }

  /** The literal [x >= v]; 0 stands for a constant, which callers rule out. */
  private int geLit(int i, int v) {
    if (v <= rootMin[i] || v > rootMax[i]) {
      throw new IllegalStateException("[" + vars[i].id() + " >= " + v + "] is a constant");
    }
    return geVar(i, v);
  }

  /** The variable of [x = v] for v in the root domain, created when missing. */
  private int eqVar(int i, int v) {
    int d = eq[i].get(v);
    if (d != LiteralMap.NONE) {
      if (transientLit[d] || needsLink(d)) {
        linkEq(i, v, d);
      }
      return d;
    }
    int lit = newLiteral(i, EQ_KIND, v);
    own(eq, i).put(v, lit);
    linkEq(i, v, lit);
    return lit;
  }

  /**
   * The variable of [x = v] for a [x != v] trail entry: an existing one, or a transient one, in no
   * clause and not linked to [x >= v] and [x >= v + 1] until it occurs in a clause. Each value a
   * constraint removes from inside a domain is such an atom, and linking each made two bound
   * literals and four clauses for it.
   */
  private int eqEntryVar(int i, int v) {
    int d = eq[i].get(v);
    if (d != LiteralMap.NONE) {
      return d;
    }
    if (!RELEASE || sat.hasProof()) {
      return eqVar(i, v);
    }
    int lit = newLiteral(i, EQ_KIND, v);
    own(eq, i).put(v, lit);
    addTransient(lit);
    return lit;
  }

  /** Links [x = v] to [x >= v] and [x >= v + 1] by clauses. */
  private void linkEq(int i, int v, int lit) {
    transientLit[lit] = false;
    if (lit < unlinkedEq.length) {
      unlinkedEq[lit] = false;
    }
    boolean atMin = v == rootMin[i];
    boolean atMax = v == rootMax[i];
    int geV = atMin ? 0 : geVar(i, v);
    int geNext = atMax ? 0 : geVar(i, v + 1);
    if (!atMin) {
      structural.add(new int[] {-lit, geV});
    }
    if (!atMax) {
      structural.add(new int[] {-lit, -geNext});
    }
    if (atMin && atMax) {
      structural.add(new int[] {lit});
    } else if (atMin) {
      structural.add(new int[] {lit, geNext});
    } else if (atMax) {
      structural.add(new int[] {lit, -geV});
    } else {
      structural.add(new int[] {lit, -geV, geNext});
    }
    equalityLiterals++;
    if (deferredAtoms > 0 && sat.value(lit) == 0) {
      // a deferred removal of v implies the new literal false, and no clause does
      EntryList found = scratchEntries;
      found.clear();
      if (trail.excludedBefore(vars[i], v, pushed, found)
          && found.size() > 0
          && trail.kind(found.get(0)) == AtomicTrail.NE) {
        addImplied(-lit, found.get(0));
      }
    }
  }

  /**
   * Whether a trail entry about to be pushed is a value removal to keep out of the solver: it has
   * no literal yet and the solver is over its {@link #literalBudget}.
   */
  private boolean defer(int entry) {
    return trail.kind(entry) == AtomicTrail.NE
        && RELEASE
        && !sat.hasProof()
        && sat.numVars() - numFree >= literalBudget
        && eq[trail.id(trail.variable(entry))].get(trail.value(entry)) == LiteralMap.NONE
        && !genericDeferred.contains(trail.reason(entry));
  }

  /**
   * Whether the solver has a trail entry's atom true. A value removal with no literal, deferred or
   * not pushed yet, is not given one: the caller explains it instead.
   */
  private boolean inSolver(int entry) {
    if (trail.kind(entry) == AtomicTrail.NE) {
      int d = eq[trail.id(trail.variable(entry))].get(trail.value(entry));
      return d != LiteralMap.NONE && sat.value(-d) > 0;
    }
    return sat.value(atomLit(entry)) > 0;
  }

  /**
   * Replaces the deferred value removals of a reason by their explanations, which are earlier on
   * the trail, until every entry left has its atom in the solver. Returns the solver literal of the
   * reason, which is {@code extra} unless an explanation brings one.
   */
  private int explainDeferred(EntryList reason, int extra) {
    EntryList stack = scratchEntries;
    stack.clear();
    for (int k = 0; k < reason.size(); k++) {
      stack.addFrom(reason, k);
    }
    reason.clear();
    // each deferred removal is explained once: explanations share them, and expanding one at each
    // citation took exponential time (a magic sequence of 80 counts)
    int seen = nextStamp();
    if (entryStamp.length < trail.size()) {
      entryStamp = Arrays.copyOf(entryStamp, Math.max(trail.size(), 2 * entryStamp.length));
    }
    while (stack.size() > 0) {
      int last = stack.size() - 1;
      int f = stack.get(last);
      if (trail.kind(f) != AtomicTrail.NE || inSolver(f)) {
        reason.addFrom(stack, last);
        stack.truncate(last);
        continue;
      }
      stack.truncate(last);
      if (entryStamp[f] == seen) {
        continue;
      }
      entryStamp[f] = seen;
      int lit = explainEntry(f, stack);
      if (lit != 0) {
        if (extra != 0 && extra != lit) {
          throw new IllegalStateException("a reason with two solver literals");
        }
        extra = lit;
      }
    }
    return extra;
  }

  /** The DIMACS literal that is true when a trail entry's atom holds. */
  private int atomLit(int entry) {
    int i = trail.id(trail.variable(entry));
    int v = trail.value(entry);
    return switch (trail.kind(entry)) {
      case AtomicTrail.GE -> geEntryLit(i, v);
      case AtomicTrail.LE -> -geEntryLit(i, v + 1);
      default -> -eqEntryVar(i, v);
    };
  }

  private int geEntryLit(int i, int v) {
    if (v <= rootMin[i] || v > rootMax[i]) {
      throw new IllegalStateException("[" + vars[i].id() + " >= " + v + "] is a constant");
    }
    return geEntryVar(i, v);
  }

  /**
   * The literal of an atom weakened by {@code slack} (see {@link EntryList#addLifted}), which
   * {@link #weakest} found; the entry's own literal when slack is 0.
   */
  private int atomLit(int entry, int slack) {
    if (slack == 0) {
      return atomLit(entry);
    }
    int i = trail.id(trail.variable(entry));
    int v = trail.value(entry);
    liftedLiterals++;
    return trail.kind(entry) == AtomicTrail.GE ? geLit(i, v - slack) : -geLit(i, v + slack + 1);
  }

  /**
   * The literal of {@code x != v} for a bound entry of x that removed v, when the solver has [x =
   * v] linked to the bounds and false before a solver trail position; otherwise the entry's own
   * literal. A missing [x = v] is made at the next {@link #externalClause}, so that later reasons
   * can cite it.
   *
   * @param entry the bound entry
   * @param v the value it removed
   * @param before the solver trail position of the literal the reason is for
   */
  private int valueOutLit(int entry, int v, int before) {
    if (!citeValues || proof != null) {
      return atomLit(entry);
    }
    int i = trail.id(trail.variable(entry));
    int d = eq[i].get(v);
    if (d == LiteralMap.NONE || transientLit[d]) {
      // made at the next external clause, not while the solver analyses a conflict
      missingValueLiterals.add((long) i << 32 | (v & 0xffffffffL));
      return atomLit(entry);
    }
    if (sat.value(-d) > 0) {
      int position = sat.trailPosition(-d);
      if (position >= 0 && position < before) {
        valueLiterals++;
        return -d;
      }
    }
    return atomLit(entry);
  }

  // whether reasons cite [x != v] for the bound entries explanations mark as one value's removal
  // (jacop.lcg.valueLiterals, default true)
  private boolean citeValues = !FALSE.equals(System.getProperty("jacop.lcg.valueLiterals"));

  /**
   * Sets whether reasons cite {@code x != v} in place of a bound entry that an explanation marks as
   * the removal of value v ({@link EntryList#addExcludedValue}), when the solver has the literal;
   * on by default (system property {@code jacop.lcg.valueLiterals}).
   *
   * @param on true to cite the value literals
   */
  public void setValueLiterals(boolean on) {
    citeValues = on;
  }

  /** Reasons' value removals cited as [x != v] in place of a bound. */
  public long valueLiterals;

  // the [x = v] literals that valueOutLit found missing: (variable index, value)
  private final Set<Long> missingValueLiterals = new LinkedHashSet<>();

  // reasons may cite literals true before this solver trail position (see weakest)
  private int liftBefore = Integer.MAX_VALUE;

  /**
   * The weakest bound from the limit to an atom's value whose literal exists and is true before
   * {@link #liftBefore}, so a reason may cite it.
   */
  private int weakest(IntVar x, boolean lower, int value, long limit) {
    LiteralMap m = ge[trail.id(x)];
    if (lower) {
      // [x >= u] for u in [limit, value), weakest first
      for (long u = m.ceilingValue(limit); u < value; u = m.ceilingValue(u + 1)) {
        if (holdsBefore(m.get((int) u))) {
          return (int) u;
        }
      }
    } else {
      // [x <= u - 1] = -[x >= u] for u in (value + 1, limit + 1], weakest (largest u) first
      for (long u = m.floorValue(limit + 1); u > value + 1L; u = m.floorValue(u - 1)) {
        if (holdsBefore(-m.get((int) u))) {
          return (int) u - 1;
        }
      }
    }
    return value;
  }

  // whether the solver has a literal true before liftBefore
  private boolean holdsBefore(int lit) {
    if (sat.value(lit) <= 0) {
      return false;
    }
    int position = sat.trailPosition(lit);
    return position >= 0 && position < liftBefore;
  }

  /** Sets the {@link #literalBudget}; 0 keeps every value removal with no literal out. */
  void setLiteralBudget(long budget) {
    literalBudget = budget;
  }

  /**
   * Returns the solver, for its settings and statistics.
   *
   * @return the CDCL solver
   */
  public CdclSolver sat() {
    return sat;
  }

  // ------------------------------------------------------------------------ root probing

  // -Djacop.lcg.probe.domain: the largest domain whose values root probing tries one by one
  private static final int PROBE_MAX_DOMAIN = Integer.getInteger("jacop.lcg.probe.domain", 64);

  // -Djacop.lcg.probe.barren: the share of its budget after which probing that found no fact stops
  private static final double PROBE_BARREN =
      Double.parseDouble(System.getProperty("jacop.lcg.probe.barren", "0.25"));

  /** Statistics of {@link #probeRoot}: whether it stopped early for finding no fact. */
  public boolean probeBarren;

  /** Statistics of {@link #probeRoot}: 0/1 variables not fixed when probing started. */
  public long probeBooleans;

  /** Statistics of {@link #probeRoot}: 0/1 variables the root's propagation fixed before it. */
  public long probeFixedBefore;

  /** Statistics of {@link #probeRoot}: other variables whose values it probes (small domains). */
  public long probeValueVariables;

  /** Statistics of {@link #probeRoot}: the values of those variables when probing started. */
  public long probeValues;

  /** Statistics of {@link #probeRoot}: literals probed. */
  public long probeProbes;

  /** Statistics of {@link #probeRoot}: failed literals, whose negation became a root fact. */
  public long probeFailed;

  /**
   * Statistics of {@link #probeRoot}: atoms that every value of a variable implies (root facts).
   */
  public long probeLifted;

  /** Statistics of {@link #probeRoot}: 0/1 variables fixed at the root by probing. */
  public long probeFixedBooleans;

  /** Statistics of {@link #probeRoot}: values removed from the small domains by probing. */
  public long probeValuesRemoved;

  /** Statistics of {@link #probeRoot}: pairs of 0/1 variables found equal or opposite. */
  public long probeEquivalences;

  /** Statistics of {@link #probeRoot}: implications x = 1 -> y = 0 between 0/1 variables. */
  public long probeExclusions;

  /** Statistics of {@link #probeRoot}: passes over the variables. */
  public long probePasses;

  /** Statistics of {@link #probeRoot}: nanoseconds spent. */
  public long probeNanos;

  /** Statistics of {@link #probeRoot}: whether the budget stopped probing before its fixpoint. */
  public boolean probeExhausted;

  // an atom of a probe's consequences, decoded at once since transient literals are reused
  private record Atom(int var, int kind, int value, boolean holds) {
    Atom negated() {
      return new Atom(var, kind, value, !holds);
    }

    // equals and hashCode written out, with the values of the generated ones (so that sets of
    // atoms keep their order): the generated ones go through method handles that stay slow until
    // compiled, and root probing of a short run spends much of its time in them (a fifth of the
    // samples of probing rectangle-packing rpp23 of the MiniZinc Challenge 2014)
    @Override
    public boolean equals(Object o) {
      return o instanceof Atom a
          && a.var == var
          && a.kind == kind
          && a.value == value
          && a.holds == holds;
    }

    @Override
    public int hashCode() {
      return ((var * 31 + kind) * 31 + value) * 31 + Boolean.hashCode(holds);
    }
  }

  private Atom atom(int lit) {
    int d = Math.abs(lit);
    int i = litVar[d];
    return i < 0 ? null : new Atom(i, litKind[d], litValue[d], lit > 0);
  }

  // the value a 0/1 variable takes when an atom of it holds, or -1 when the atom is not of one
  private int booleanValue(Atom a) {
    if (!isBoolean(a.var)) {
      return -1;
    }
    // [x >= 1] or [x = v] for v in {0, 1}
    int v = a.kind == GE_KIND ? 1 : a.value;
    return a.holds ? v : 1 - v;
  }

  private boolean isBoolean(int i) {
    return i >= 0 && i < vars.length && vars[i] != null && rootMin[i] == 0 && rootMax[i] == 1;
  }

  // whether the store's domains imply an atom already
  private boolean entailed(Atom a) {
    IntDomain d = vars[a.var].dom();
    if (a.kind == GE_KIND) {
      return a.holds ? d.min() >= a.value : d.max() < a.value;
    }
    return a.holds ? d.singleton(a.value) : !d.contains(a.value);
  }

  private int literalOf(Atom a) {
    int d = a.kind == GE_KIND ? geLit(a.var, a.value) : eqVar(a.var, a.value);
    return a.holds ? d : -d;
  }

  private Set<Atom> consequences(int[] implied) {
    Set<Atom> atoms = new HashSet<>(implied.length * 2);
    for (int l : implied) {
      Atom a = atom(l);
      if (a != null) {
        atoms.add(a);
      }
    }
    return atoms;
  }

  // the outcome of probing one variable
  private static final int REFUTED = -1;
  private static final int NOTHING = 0;
  private static final int FACTS = 1;

  /**
   * Failed-literal probing at the root, which only adds facts: each value of each 0/1 variable,
   * then each value of each variable with a small domain, is assumed in turn and propagated by the
   * clauses and the store's constraints. A value that fails is removed at the root; an atom that
   * every value of a variable implies holds at the root (lifting). The model itself is not changed.
   * Pairs of 0/1 variables found equal or opposite, and implications x = 1 -> y = 0 (the edges of
   * at-most-one cliques), are counted. Passes repeat while a pass adds facts and the budget lasts.
   *
   * <p>Failed literals and lifting are the classic SAT probing techniques: J. W. Freeman,
   * Improvements to propositional satisfiability search algorithms, PhD thesis, University of
   * Pennsylvania, 1995; I. Lynce and J. Marques-Silva, Probing-based preprocessing techniques for
   * propositional satisfiability, ICTAI 2003; for mixed integer programs M. W. P. Savelsbergh,
   * Preprocessing and probing techniques for mixed integer programming problems, ORSA Journal on
   * Computing 6(4), 1994. Probing every value of a variable is singleton consistency at the root:
   * R. Debruyne and C. Bessière, Some practicable filtering techniques for the constraint
   * satisfaction problem, IJCAI 1997.
   *
   * @param budgetNanos the time probing may take
   * @return false when probing proved that the constraints have no solution
   */
  public boolean probeRoot(long budgetNanos) {
    // the failures of probes are not the search's: counted, they would steer dom/wdeg, afc and
    // activity to the probed values. On XCSP 2022 BlockedQueens-56-1860437025 (661 failed probes
    // in 0.8 s) free search found no solution in 600 s on three seeds; without them 8-31 s
    boolean weights = store.variableWeightManagement;
    boolean afc = store.afcManagement();
    boolean activity = store.activityManagement();
    store.variableWeightManagement = false;
    store.afcManagement(false);
    store.activityManagement(false);
    try {
      return probeRootUncounted(budgetNanos);
    } finally {
      store.variableWeightManagement = weights;
      store.afcManagement(afc);
      store.activityManagement(activity);
    }
  }

  private boolean probeRootUncounted(long budgetNanos) {
    long start = sat.now();
    long end = budgetNanos >= Long.MAX_VALUE - start ? Long.MAX_VALUE : start + budgetNanos;
    end = Math.min(end, sat.deadline());
    if (rootFailed || proof != null) {
      // probing is not logged under a proof: the search that follows derives a failure at the root
      return proof != null;
    }
    encodeGraphs();
    // the clauses added since the solver was made (graphs, collected clauses) propagate first, so
    // that only what probing adds is counted
    if (!propagateRoot()) {
      rootFailed = true;
      return false;
    }
    List<Integer> booleans = new ArrayList<>();
    List<Integer> valued = new ArrayList<>();
    for (int i = 0; i < vars.length; i++) {
      if (isBoolean(i) && vars[i].singleton()) {
        probeFixedBefore++;
      } else if (isBoolean(i)) {
        booleans.add(i);
      } else if (vars[i] != null && !vars[i].singleton() && vars[i].getSize() <= PROBE_MAX_DOMAIN) {
        valued.add(i);
        probeValues += vars[i].getSize();
      }
    }
    probeBooleans = booleans.size();
    probeValueVariables = valued.size();
    try {
      boolean changed = true;
      while (changed) {
        changed = false;
        probePasses++;
        for (List<Integer> group : List.of(booleans, valued)) {
          for (int i : group) {
            long now = sat.now();
            if (now > end) {
              probeExhausted = true;
              return true;
            }
            if (probeFailed + probeLifted == 0 && now - start > PROBE_BARREN * (end - start)) {
              // a share of the budget gave nothing: the rest would most likely give nothing too
              probeBarren = true;
              return true;
            }
            int outcome = isBoolean(i) ? probeBoolean(i) : probeValues(i, end);
            if (outcome == REFUTED) {
              rootFailed = true;
              return false;
            }
            changed |= outcome == FACTS;
          }
        }
      }
      return true;
    } finally {
      probeNanos += sat.now() - start;
      if (!rootFailed && !propagateRoot()) {
        rootFailed = true;
      }
      for (int i : booleans) {
        if (vars[i].singleton() || sat.value(geLit(i, 1)) != 0) {
          probeFixedBooleans++;
        }
      }
      long left = 0;
      for (int i : valued) {
        left += vars[i].getSize();
      }
      probeValuesRemoved = probeValues - left;
    }
  }

  // probes both values of a 0/1 variable
  private int probeBoolean(int i) {
    int one = geLit(i, 1);
    if (vars[i].singleton() || sat.value(one) != 0) {
      return NOTHING;
    }
    probeProbes++;
    int[] upImplied = probe(one);
    if (!sat.isOk()) {
      return REFUTED;
    }
    if (upImplied == null) {
      probeFailed++;
      return sat.addClause(-one) ? FACTS : REFUTED;
    }
    if (sat.value(one) != 0) {
      return NOTHING;
    }
    Set<Atom> up = consequences(upImplied);
    probeProbes++;
    int[] downImplied = probe(-one);
    if (!sat.isOk()) {
      return REFUTED;
    }
    if (downImplied == null) {
      probeFailed++;
      return sat.addClause(one) ? FACTS : REFUTED;
    }
    if (sat.value(one) != 0) {
      return NOTHING;
    }
    if (probeConflicts != null) {
      recordConflicts(i, 1, up);
      recordConflicts(i, 0, consequences(downImplied));
    }
    List<Atom> lifted = new ArrayList<>();
    for (int l : downImplied) {
      Atom a = atom(l);
      if (a == null) {
        continue;
      }
      if (up.contains(a)) {
        lifted.add(a);
      }
      if (booleanValue(a) >= 0 && a.var > i && up.contains(a.negated())) {
        // x = 0 -> y = b and x = 1 -> y = 1 - b: y equals x or its negation
        probeEquivalences++;
      }
    }
    for (Atom a : up) {
      if (a.var > i && booleanValue(a) == 0) {
        probeExclusions++;
      }
    }
    return addLifted(lifted);
  }

  // the conflicts (x = value, y = 1 - b) of the implications x = value -> y = b found by a probe
  private void recordConflicts(int i, int value, Set<Atom> implied) {
    for (Atom a : implied) {
      int b = booleanValue(a);
      if (b >= 0 && a.var != i && probeConflicts.size() < probeConflictCap) {
        probeConflicts.add(new IntVar[] {vars[i], vars[a.var]});
        probeConflictValues.add(new int[] {value, 1 - b});
      }
    }
  }

  // the conflicts between values of 0/1 variables that probing found, when they are kept
  private List<IntVar[]> probeConflicts;
  private List<int[]> probeConflictValues;
  private int probeConflictCap;

  // when (sat.now()) the next run of the search from the root probes it first, or 0
  private long delayedProbeAt;
  private long delayedProbeBudget;

  /**
   * Probes the root ({@link #probeRoot}) at the start of the first run of the search from the root
   * after a time, between runs of branch and bound, so that instances solved before it do not pay
   * for probing. A satisfaction search is one run and is not probed.
   *
   * @param atNanos the time of {@link CdclSolver#now} after which the next run probes first
   * @param budgetNanos the time probing may take
   */
  public void setDelayedProbe(long atNanos, long budgetNanos) {
    delayedProbeAt = atNanos == 0 ? 1 : atNanos;
    delayedProbeBudget = budgetNanos;
  }

  /**
   * Keeps the conflicts that the next {@link #probeRoot} finds between values of 0/1 variables: x =
   * a and y = b cannot hold together because probing x = a implied y = 1 - b. They are the edges of
   * the at-most-one cliques (and, two by two, the equivalences) that the linear relaxation can use
   * as clique rows.
   *
   * @param cap the most conflicts kept
   */
  public void keepProbeConflicts(int cap) {
    probeConflicts = new ArrayList<>();
    probeConflictValues = new ArrayList<>();
    probeConflictCap = cap;
  }

  /**
   * Returns the conflicts kept by {@link #keepProbeConflicts}.
   *
   * @return pairs of 0/1 variables
   */
  public List<IntVar[]> probeConflicts() {
    return probeConflicts == null ? List.of() : probeConflicts;
  }

  /**
   * Returns the values of the conflicts of {@link #probeConflicts}, at the same positions.
   *
   * @return pairs of values, each 0 or 1
   */
  public List<int[]> probeConflictValues() {
    return probeConflictValues == null ? List.of() : probeConflictValues;
  }

  // probes each value of a variable with a small domain
  private int probeValues(int i, long end) {
    int outcome = NOTHING;
    Set<Atom> common = null;
    boolean complete = true;
    for (ValueEnumeration e = vars[i].dom().cloneLight().valueEnumeration();
        e.hasMoreElements(); ) {
      int v = e.nextElement();
      if (!vars[i].dom().contains(v)) {
        continue;
      }
      if (vars[i].singleton() || sat.now() > end) {
        complete = false;
        break;
      }
      int lit = eqVar(i, v);
      if (sat.value(lit) != 0) {
        complete &= sat.value(lit) < 0;
        continue;
      }
      probeProbes++;
      int[] implied = probe(lit);
      if (!sat.isOk()) {
        return REFUTED;
      }
      if (implied == null) {
        probeFailed++;
        if (!sat.addClause(-lit)) {
          return REFUTED;
        }
        outcome = FACTS;
        continue;
      }
      if (sat.value(lit) != 0) {
        complete = false;
        continue;
      }
      if (common == null) {
        common = consequences(implied);
      } else if (!common.isEmpty()) {
        // once no atom is common to the values probed, the rest cannot lift one
        common.retainAll(consequences(implied));
      }
    }
    if (complete && common != null && !common.isEmpty()) {
      int lifted = addLifted(new ArrayList<>(common));
      if (lifted != NOTHING) {
        return lifted;
      }
    }
    return outcome;
  }

  private int addLifted(List<Atom> lifted) {
    int outcome = NOTHING;
    for (Atom a : lifted) {
      if (entailed(a)) {
        continue;
      }
      int lit = literalOf(a);
      if (sat.value(lit) > 0) {
        continue;
      }
      probeLifted++;
      outcome = FACTS;
      if (!sat.addClause(lit)) {
        return REFUTED;
      }
    }
    return outcome;
  }

  // propagates the root, with the store's constraints, by probing an atom not decided yet
  private boolean propagateRoot() {
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] != null && !vars[i].singleton()) {
        int lit = geLit(i, vars[i].max());
        if (sat.value(lit) == 0) {
          probe(lit);
          return sat.isOk();
        }
      }
    }
    return sat.isOk();
  }

  /**
   * Solves the store's constraints.
   *
   * @return {@link CdclSolver#SAT}, {@link CdclSolver#UNSAT} or {@link CdclSolver#UNKNOWN}
   */
  public int solve() {
    int result = tree != null ? solveInTree() : solve(new int[0]);
    if (objective < 0) {
      finishProof(result, false);
    }
    return result;
  }

  private int solve(int... assumed) {
    encodeGraphs();
    startProof();
    if (rootFailed) {
      return CdclSolver.UNSAT;
    }
    if (delayedProbeAt != 0 && assumed.length == 0 && sat.now() >= delayedProbeAt) {
      // the search has run for a while without an answer: probe the root, now with the learnt
      // clauses and the bound of the best solution
      delayedProbeAt = 0;
      if (!probeRoot(delayedProbeBudget)) {
        return CdclSolver.UNSAT;
      }
    }
    solution = null;
    exchangeShared();
    // clauses propagate between constraints: each consistency() returns after a pruning constraint
    store.setReturnAfterPruning(!fullFixpoint);
    int result;
    try {
      result = sat.solve(assumed);
    } finally {
      store.setReturnAfterPruning(false);
    }
    if (proof != null && result == CdclSolver.UNSAT && assumed.length > 0 && sat.isOk()) {
      // the clause that one of the failed assumptions is false, which unit propagation derives
      // from the clauses the solver has, as conflict analysis did
      int[] localFailed = sat.failedAssumptions();
      int[] clause = new int[localFailed.length];
      for (int k = 0; k < localFailed.length; k++) {
        clause[k] = -localFailed[k];
      }
      if (clause.length > 0) {
        proof.lemma(proofClause(clause));
      }
    }
    // the solver leaves its last assignment without notifying; the store goes back to the root
    notifyBacktrack(0);
    exchangeShared();
    if (RucopTrace.SOLVES) {
      RucopTrace.line(
          "%% SOLVE n="
              + assumed.length
              + " first="
              + (assumed.length > 0 ? assumed[0] : 0)
              + " r="
              + result
              + " conflicts="
              + sat.conflicts
              + " work="
              + sat.work()
              + " best="
              + (best == null || objective < 0 ? "none" : best[objective])
              + " core_lb="
              + (coreSearch == null ? "none" : coreSearch.lowerBound));
    }
    return result;
  }

  /**
   * Minimises a variable by branch and bound inside one search: at each solution the solver gets
   * the clause that the objective is smaller and backjumps, keeping its learnt clauses, until no
   * solution is left. {@link #value} then gives the best solution found.
   *
   * @param objective the variable to minimise
   * @return {@link CdclSolver#SAT} when the best solution is optimal, {@link CdclSolver#UNSAT} when
   *     there is no solution, or {@link CdclSolver#UNKNOWN} when a limit stopped the search
   */
  public int minimize(IntVar objective) {
    minimizeStart = sat.now();
    lastImprovement = minimizeStart;
    clauseObjective = objective;
    encodeGraphs();
    this.objective = trail.id(objective);
    best = null;
    lastBound = Long.MIN_VALUE;
    takeIncumbent();
    if (proof != null && coreShare > 0) {
      // the core-guided phase sums the model's lines, so the proof starts before it
      startProof();
    }
    coreSearch = coreShare > 0 ? CoreSearch.of(this, objective) : null;
    if (coreSearch == null || tree != null || (bisectGap > 0 && proof == null)) {
      // the core-guided phase takes the incumbent's bound only after it (requireBetter): under it
      // every stratum must improve, which made upgradeability rand653 (MaxSAT 2024) and
      // warehouses cap91 find no core, and lose proofs of 8 s and 7 s
      boundIncumbent();
    }
    uncoredBisection = false;
    uncoredSwitch = Long.MAX_VALUE;
    int result;
    // a conflict limit set before bounds the core-guided phase and branch and bound
    conflictCap = sat.conflictLimit();
    try {
      if (tree != null) {
        result = solveInTree();
      } else if (bisectGap > 0 && proof == null) {
        result = minimizeByBisection();
      } else if (coreSearch == null
          && coreShare > 0
          && BISECT_UNCORED
          && lowerBoundShare > 0
          && proof == null) {
        // an objective that is no linear sum, so the core-guided phase cannot take it: after some
        // conflicts of branch and bound with lower-bound runs, dichotomic probes of its bound until
        // the bound meets the best solution
        uncoredSwitch = sat.conflicts + bisectUncoredAfter;
        result = minimizeWithLowerBoundSearch();
      } else if (coreSearch != null) {
        result = minimizeWithCores();
      } else {
        result = interleaved() ? minimizeWithLowerBoundSearch() : branchAndBound();
      }
    } finally {
      this.objective = -1;
      sat.setConflictLimit(Long.MAX_VALUE);
      conflictCap = Long.MAX_VALUE;
    }
    solution = best;
    if (proof != null) {
      int id = this.objective;
      this.objective = trail.id(objective);
      finishProof(result, true);
      this.objective = id;
    }
    if (result == CdclSolver.UNKNOWN && !sharedBoundUnreachable) {
      return CdclSolver.UNKNOWN;
    }
    // SAT when the solution has the smallest value of the objective, UNSAT when none is better
    return best == null ? CdclSolver.UNSAT : CdclSolver.SAT;
  }

  /**
   * Runs core-guided search, then branch and bound from its best solution and lower bound. The
   * core-guided search takes at most its share of the time left (its budget of conflicts when there
   * is no deadline), and stops early when one call of the solver needs more than its limit of
   * conflicts: a sign that it no longer finds cores or solutions quickly. It also stops when it has
   * no solution of its own after a third of its time. Under a solution bound, every solution the
   * core-guided search finds would have to improve, which makes its strata hard, so the bound comes
   * only after it. Branch and bound then starts from the variables' activity before the core-guided
   * search.
   */
  // the most times the core-guided phase gets another share of the time
  private static final int MAX_CORE_EXTENSIONS = 8;

  // -Djacop.lcg.coreSkip=false: the core-guided phase runs after its probe even when the probe's
  // rate could not raise the bound to the objective's root bound
  private static final boolean CORE_SKIP =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.coreSkip", Boolean.TRUE.toString()));

  // the share of the core-guided phase that measures its rate when the objective's root bound is
  // above the cores' lower bound
  private static final double CORE_TRIAL =
      Double.parseDouble(System.getProperty("jacop.lcg.coreTrial", "0.1"));

  /**
   * Statistics: core-guided phases skipped after the probe, as below the objective's root bound.
   */
  public long coreSkips;

  // -Djacop.lcg.coreProbeSkip=false: the core-guided phase runs after branch and bound also when
  // its probe stopped without a solution of its own
  private boolean coreProbeSkip =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.coreProbeSkip", Boolean.TRUE.toString()));

  // -Djacop.lcg.coreProbeHalfWay=false: the probe skip also when the probe raised the cores' lower
  // bound at least as far as it is still below the best solution of branch and bound
  private static final boolean PROBE_HALF_WAY =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.coreProbeHalfWay", "true"));

  /** Statistics: core-guided phases skipped as their probe found no solution of its own. */
  public long probeSkips;

  /**
   * Statistics: core-guided phases that ran after a probe without a solution of its own, as the
   * probe raised the lower bound at least as far as it is still below the best solution.
   */
  public long probeHalfWays;

  /**
   * Whether the search is too slow for branch and bound to prove the optimum (fewer than
   * jacop.lcg.coreProbeSlowRate conflicts per second of work), while the cores of the probe raised
   * the lower bound fast enough to meet the best solution of branch and bound within the work of
   * the core-guided phase ({@link CoreSearch#canReach}, from the mark set before the probe). The
   * probe then found no solution of its own because the solutions are far from its bound, not
   * because the cores are weak, and slow branch and bound gives way to search without learning,
   * which proves nothing: on multi-agent path finding (MiniZinc Challenge 2022 ins_g16_p10_a30) the
   * probe raised the bound from 30 to 110 in 2 % of the work and stopped without a solution;
   * skipping the phase left the proof to branch and bound, which did not prove the optimum 334 in
   * 1200 s, while the phase proves it in 119 s.
   */
  private boolean probeRateReaches() {
    if (!PROBE_RATE) {
      return false;
    }
    long bestCost = bestObjective();
    if (bestCost == Long.MAX_VALUE
        || (double) sat.conflicts * 1000 * WORK_PER_MS >= PROBE_SLOW_RATE * sat.work()
        || coreSearch.lowerBound <= coreSearch.markBound()
        || !coreSearch.canReach(bestCost, (long) (coreShare * workLeft()))) {
      return false;
    }
    probeRateKeeps++;
    return true;
  }

  // -Djacop.lcg.coreProbeRate=false: the probe skip also when the cores of the probe rose fast
  // enough to meet the best solution within the phase
  private static final boolean PROBE_RATE =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.coreProbeRate", "true"));

  // the conflicts per second of work (WORK_PER_MS * 1000) under which the search counts as too slow
  // for branch and bound to prove the optimum (see probeRateReaches): ma-path-finding made 3 to 9
  // by
  // the probe's end, the instances where the skip pays (city-position, gt-sort, trains,
  // java-routing, fox-geese-corn) 260 to 470
  private static final double PROBE_SLOW_RATE =
      Double.parseDouble(System.getProperty("jacop.lcg.coreProbeSlowRate", "50"));

  /**
   * Statistics: core-guided phases run after a probe without a solution of its own, as the probe
   * raised the lower bound fast enough (see {@link #probeRateReaches}).
   */
  public long probeRateKeeps;

  /**
   * Whether the core-guided probe raised the lower bound at least as far as it is still below the
   * best solution, so that the rest of the phase runs even without a solution of the probe's own:
   * on MaxSAT Evaluation 2024's xai-mindset2 iris the probe's cores took the bound from 0 to 77 in
   * 0.4 s, the optimum is 87, and skipping the phase left the bound at 49 after 240 s, while the
   * phase proves the optimum in 4 s.
   */
  private boolean halfWayAfterProbe() {
    if (!PROBE_HALF_WAY || !coreSearch.halfWay()) {
      return false;
    }
    probeHalfWays++;
    return true;
  }

  // -Djacop.lcg.boundDive=<share>: share of the work left for a search for a solution at the
  // objective's root bound before the core-guided probe, when that bound is above the cores' lower
  // bound; 0 turns it off
  private double boundDiveShare =
      Double.parseDouble(System.getProperty("jacop.lcg.boundDive", "0.002"));

  /**
   * Sets the share of the work left for the search for a solution at the objective's root bound
   * that runs before the core-guided probe of {@link #minimize} when that bound is above the cores'
   * lower bound ({@code -Djacop.lcg.boundDive}, default 0.002).
   *
   * @param share the share, 0 for no such search
   */
  public void setBoundDive(double share) {
    boundDiveShare = share;
  }

  // -Djacop.lcg.boundDiveConflicts=<n>: the most conflicts of that search
  private static final long BOUND_DIVE_CONFLICTS =
      Long.getLong("jacop.lcg.boundDiveConflicts", 1000);

  /** Statistics: searches for a solution at the objective's root bound before the cores. */
  public long boundDives;

  /** Statistics: searches for a solution at the objective's root bound that found one. */
  public long boundDiveSolutions;

  /**
   * Searches, for {@link #boundDiveShare} of the work left, for a solution whose objective is at
   * its root bound, under an assumption, so that no other solution is kept: when it finds none, the
   * schedule goes on as without it.
   *
   * @return SAT with an optimal solution, UNKNOWN otherwise
   */
  private int diveAtRootBound() {
    long deadline = sat.deadline();
    boundDives++;
    final double[] saved = activity.clone();
    final double savedInc = activityInc;
    final int[] savedTarget = targetValue == null ? null : targetValue.clone();
    final boolean[] savedTargetSet = targetSet == null ? null : targetSet.clone();
    final int savedTargetTrail = targetTrail;
    setPhaseLimits(boundDiveShare, deadline);
    sat.setConflictLimit(Math.min(conflictCap, sat.conflicts + BOUND_DIVE_CONFLICTS));
    coreMode = true; // a solution ends the call of the solver without a clause
    try {
      solve(-geLit(objective, rootMin[objective] + 1));
    } finally {
      coreMode = false;
      endPhase(deadline);
    }
    if (best != null && best[objective] <= rootMin[objective]) {
      boundDiveSolutions++;
      return CdclSolver.SAT;
    }
    // without a solution the schedule goes on from the activity and target phases before the
    // search, which bumped the variables of conflicts under its assumption: vrplc9_5_10_s2 (2023)
    // took 85 s instead of 28 s with them, work-task-variation seed-8 lost its proof in 240 s
    System.arraycopy(saved, 0, activity, 0, Math.min(saved.length, activity.length));
    activityInc = savedInc;
    if (savedTarget != null && targetValue != null && savedTarget.length == targetValue.length) {
      System.arraycopy(savedTarget, 0, targetValue, 0, savedTarget.length);
      System.arraycopy(savedTargetSet, 0, targetSet, 0, savedTargetSet.length);
      targetTrail = savedTargetTrail;
    }
    rebuildHeap(heap);
    rebuildHeap(wide);
    rebuildHeap(lateHeap);
    return CdclSolver.UNKNOWN;
  }

  private int minimizeWithCores() {
    long millis = timeLimitMillis;
    if (millis <= 0 && sat.deadline() != Long.MAX_VALUE) {
      millis = Math.max(1, (sat.deadline() - sat.now()) / 1_000_000L);
    }
    workEnd = millis > 0 ? sat.work() + millis * WORK_PER_MS : Long.MAX_VALUE;
    int result;
    if (coresWithoutSolutionOnly) {
      boundIncumbent(); // with a solution, branch and bound keeps the time
      result = firstSolutionBeforeCores();
      if (result == CdclSolver.UNSAT) {
        return result;
      }
      if (best != null) {
        // a solution: branch and bound goes on, as without the core-guided phase
        return interleaved() ? minimizeWithLowerBoundSearch() : branchAndBound();
      }
      if (sat.now() > sat.deadline()) {
        return result;
      }
    } else if (coreDelayShare > 0) {
      boolean probeWithoutSolution = false;
      if (boundDiveShare > 0
          && coreProbeShare > 0
          && workEnd != Long.MAX_VALUE
          && coreSearch.lowerBound < rootMin[objective]
          && rootMin[objective] < rootMax[objective]) {
        // the root bound of the objective (from the linear relaxation, say) is above the cores'
        // lower bound: a short search for a solution at that bound goes first, as such a solution
        // is optimal. The cores start below what is already proved: on nfc (Challenge 2022) the
        // relaxation's bound is the optimum, which the probe delayed by 0.67 % of the time limit
        result = diveAtRootBound();
        if (result != CdclSolver.UNKNOWN || sat.now() > sat.deadline()) {
          return result;
        }
      }
      if (coreProbeShare > 0) {
        long stops = coreSearch.noSolutionStops;
        coreSearch.mark();
        result = runCores(coreProbeShare, coreDelayBudget, false);
        if (result != CdclSolver.UNKNOWN || sat.now() > sat.deadline()) {
          return result;
        }
        probeWithoutSolution = coreSearch.noSolutionStops > stops;
      }
      int[] given = best; // the incumbent, which is no solution of branch and bound
      result = minimizeBeforeCores();
      if (result != CdclSolver.UNKNOWN || sat.now() > sat.deadline()) {
        return result;
      }
      if (coreProbeSkip
          && probeWithoutSolution
          && best != null
          && best != given
          && !halfWayAfterProbe()
          && !probeRateReaches()) {
        // the probe found no solution of its own while branch and bound did: the rest of the phase
        // stops the same way after a third of its work and gives the time back
        probeSkips++;
        return afterCores();
      }
    }
    double share = coreShare;
    if (CORE_SKIP && workEnd != Long.MAX_VALUE && coreSearch.lowerBound < rootMin[objective]) {
      // the root bound of the objective (from the linear relaxation, say) is above the cores' lower
      // bound: a trial part of the phase measures how fast the cores raise it, and the rest of the
      // phase runs only if they could reach the root bound at that rate. Below it they prove
      // nothing, and branch and bound needs the time for the solutions: concert-hall-cap 2024
      // 200_20 found no better solution during 32 s of cores that raised the bound a twentieth of
      // the way to the root bound
      coreSearch.mark();
      result = runCores(CORE_TRIAL * coreShare, coreBudget, false);
      if (result != CdclSolver.UNKNOWN) {
        return result;
      }
      share = (1 - CORE_TRIAL) * coreShare / (1 - CORE_TRIAL * coreShare);
      boolean reach = coreSearch.canReach(rootMin[objective], (long) (share * workLeft()));
      if (!reach) {
        coreSkips++;
        return afterCores();
      }
    }
    double[] saved = CORE_RESTORE ? activity.clone() : null;
    double savedInc = activityInc;
    result = runCores(share, coreBudget, true);
    if (result != CdclSolver.UNKNOWN) {
      return result;
    }
    if (saved != null) {
      // the core phase bumped the variables of conflicts under its assumptions, which mislead
      // branch and bound: harmony-brother reached the optimum's bound in 8 s and then did not find
      // the optimum, which branch and bound alone proves in 35 s
      System.arraycopy(saved, 0, activity, 0, Math.min(saved.length, activity.length));
      activityInc = savedInc;
      rebuildHeap(heap);
      rebuildHeap(wide);
      rebuildHeap(lateHeap);
    }
    return afterCores();
  }

  /** Branch and bound after the core-guided phase, from its best solution. */
  private int afterCores() {
    if (!requireBetter()) {
      return CdclSolver.SAT;
    }
    return interleaved() ? minimizeWithLowerBoundSearch() : branchAndBound();
  }

  /** Whether runs of branch and bound alternate with lower-bound or neighbourhood runs. */
  private boolean interleaved() {
    return proof == null && (lowerBoundShare > 0 || lns != null);
  }

  /**
   * Runs core-guided search for a share of the work left (see {@link #setTimeLimit}), or a number
   * of conflicts when there is neither a time limit nor a deadline. A later run picks up where this
   * one stopped. When extend is set, a run that stopped while its lower bound, at its rate so far,
   * would meet the best solution before the end of the run gets another share of the work left. So
   * does a run that stopped as too slow for the work left of its share once the run brought its
   * lower bound half way to the best solution (jp-encoding data1000 stopped after 94 cores, 1,800
   * below the best solution and 2,800 above the bound the run started from, and is proved in 2 s
   * more); further from it, branch and bound needs the time more (concert-hall-cap, 18,500 below
   * and 3,500 above, lost its proof). A run that did not raise the bound is not extended
   * (concert-hall-cap spent two extensions, half of the time left each, at one bound).
   */
  private int runCores(double share, long conflicts, boolean extend) {
    long deadline = sat.deadline();
    coreMode = true;
    try {
      if (workEnd == Long.MAX_VALUE) {
        return coreSearch.run(sat.conflicts + conflicts, coreCallLimit);
      }
      runDeadline = deadline;
      givenBack = 0;
      long full = setPhaseLimits(share, deadline);
      int result;
      if (CORE_NO_SOLUTION > 0) {
        // without a solution of its own by this share of the phase, branch and bound gets the time
        long now = sat.work();
        sat.setWorkLimit(now + (long) (CORE_NO_SOLUTION * (full - now)));
        result = coreSearch.run(Long.MAX_VALUE, coreCallLimit);
        if (result == CdclSolver.UNKNOWN && sat.work() >= sat.workLimit()) {
          if (ownSolution()) {
            sat.setWorkLimit(CoreSearch.GIVE_BACK ? full + givenBack : full);
            result = coreSearch.run(Long.MAX_VALUE, coreCallLimit);
          } else {
            coreSearch.noSolutionStops++;
          }
        }
      } else {
        result = coreSearch.run(Long.MAX_VALUE, coreCallLimit);
      }
      for (int extension = 0;
          extend
              && extension < MAX_CORE_EXTENSIONS
              && result == CdclSolver.UNKNOWN
              && extendCores(deadline);
          extension++) {
        setPhaseLimits(share, deadline);
        result = coreSearch.run(Long.MAX_VALUE, coreCallLimit);
      }
      return result;
    } finally {
      coreMode = false;
      endPhase(deadline);
    }
  }

  /**
   * Gives a phase of the core-guided schedule its share of the work left (see {@link #workLeft}):
   * the solver's work limit, and, with a deadline, a deadline at {@link #CLOCK_SLACK} times that
   * share of the time left, which stops the phase only where the work is much slower than {@link
   * #WORK_PER_MS}.
   *
   * @return the work limit set
   */
  private long setPhaseLimits(double share, long deadline) {
    if (deadline != Long.MAX_VALUE) {
      long now = sat.now();
      double slack = Math.min(1, CLOCK_SLACK * share);
      sat.setDeadline(now + (long) (slack * Math.max(0, deadline - now)));
    }
    long limit = sat.work() + (long) (share * workLeft());
    sat.setWorkLimit(limit);
    return limit;
  }

  // the deadline of the run around a phase of the core-guided schedule, and the work the phase was
  // given back since it started (see #giveBack)
  private long runDeadline = Long.MAX_VALUE;
  private long givenBack;

  /**
   * Gives a phase of the core-guided schedule back the given work and time, which its searches
   * spent on tests that proved nothing (core exhaustion that refutes nothing, the objective's
   * probes): its work limit and its clock move by as much, the clock no later than the run's
   * deadline, and the work also counts once the phase, with a solution of its own, goes on past the
   * share it gets without one ({@link #CORE_NO_SOLUTION}). HaplotypeAssembly (MaxSAT Evaluation
   * 2024) gave back 77M work, 38 s at {@link #WORK_PER_MS}, and its phase stopped twice on the
   * clock.
   */
  void giveBack(long work, long nanos) {
    givenBack += work;
    if (sat.workLimit() != Long.MAX_VALUE) {
      sat.setWorkLimit(sat.workLimit() + work);
    }
    long deadline = sat.deadline();
    if (runDeadline != Long.MAX_VALUE && deadline < runDeadline && nanos > 0) {
      sat.setDeadline(deadline > runDeadline - nanos ? runDeadline : deadline + nanos);
    }
  }

  /** Restores the limits of the run after a phase of the core-guided schedule. */
  private void endPhase(long deadline) {
    if (sat.deadline() < deadline && sat.now() > sat.deadline()) {
      clockStops++;
    }
    runDeadline = Long.MAX_VALUE;
    sat.setDeadline(deadline);
    sat.setWorkLimit(Long.MAX_VALUE);
    sat.setConflictLimit(conflictCap);
  }

  /** The work left before the end of the run, as the core-guided schedule counts it. */
  private long workLeft() {
    return Math.max(0, workEnd - sat.work());
  }

  /** The work at which the core-guided schedule counts the run as over. */
  long workEnd() {
    return workEnd;
  }

  /**
   * The work of the solver per millisecond of a time limit, from which the core-guided phase and
   * the branch and bound before it take their shares, so that a run repeats with the same limit
   * whatever the load of the machine. The work is the propagated literals plus {@link
   * #WORK_PER_CALL} per consistency call of a constraint.
   */
  static final long WORK_PER_MS = Long.getLong("jacop.lcg.workPerMs", 2_000);

  // the work of one consistency call of a constraint, in propagated literals
  static final long WORK_PER_CALL = Long.getLong("jacop.lcg.workPerCall", 3);

  // a phase also stops at this many times its share of the time left, where the work is slower
  private static final double CLOCK_SLACK =
      Double.parseDouble(System.getProperty("jacop.lcg.clockSlack", "1.5"));

  /** Statistics: phases of the core-guided schedule stopped by the clock, not by their work. */
  public long clockStops;

  // -Djacop.lcg.coreAnySolution=true: the old test, any best solution, also one of branch and
  // bound before the phase
  private static final boolean CORE_ANY_SOLUTION =
      "true".equals(System.getProperty("jacop.lcg.coreAnySolution"));

  /**
   * Whether the core-guided phase has a solution of its own, which lets it run past the share of
   * its time that {@link #CORE_NO_SOLUTION} gives it without one. Solutions of branch and bound
   * before the phase do not count: there nearly always is one, and city-position spent half of its
   * time in cores that raised the bound to 435 against an optimum of 3,493.
   */
  private boolean ownSolution() {
    return CORE_ANY_SOLUTION ? best != null : coreSearch.stratumSolutions > 0;
  }

  // -Djacop.lcg.coreExtendRecent=false: extensions measure the bound's rate since the phase's start
  // only
  private static final boolean CORE_EXTEND_RECENT =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.coreExtendRecent", "true"));

  /**
   * Whether the core-guided run that just stopped gets another share of the time left before the
   * given deadline, as {@link #runCores} describes. The lower bound must also meet the best
   * solution at its rate over the second half of the phase ({@link CoreSearch#closingRecently}):
   * the rate since the start counts the fast rise from a far initial bound, and on chessboard3
   * (2023, -f, 1200 s) gave a 426 s extension that raised the bound by 3 of the 13 it lacked.
   */
  private boolean extendCores(long deadline) {
    if (sat.now() > deadline || !coreSearch.rose() || !coreSearch.closing(workEnd)) {
      return false;
    }
    if (CORE_EXTEND_RECENT && !coreSearch.closingRecently(workEnd)) {
      return false;
    }
    return sat.work() >= sat.workLimit() || !coreSearch.exhausted() && coreSearch.halfWay();
  }

  /**
   * Runs branch and bound for the share of the time left that {@link #setCoreDelay} gives it (its
   * budget of conflicts when there is no deadline), before core-guided search. Easy models, which
   * branch and bound proves in a few conflicts, are then done before the core-guided phase spends
   * its share on cores that raise the lower bound slowly. The bound that each solution must improve
   * is an assumption, not a clause: under a bound every stratum of the core-guided phase would have
   * to improve, which makes its strata hard. Clauses learnt under an assumption hold without it.
   */
  /**
   * Runs branch and bound for the share of the time left that {@link #setCoreDelay} gives it,
   * before the core-guided phase that {@link #setCoresWithoutSolutionOnly} runs only without a
   * solution. With one, branch and bound goes on as without the core-guided phase.
   */
  private int firstSolutionBeforeCores() {
    long deadline = sat.deadline();
    if (workEnd != Long.MAX_VALUE) {
      setPhaseLimits(coreDelayShare, deadline);
    } else {
      sat.setConflictLimit(Math.min(conflictCap, sat.conflicts + coreDelayBudget));
    }
    try {
      return branchAndBound();
    } finally {
      endPhase(deadline);
    }
  }

  // -Djacop.lcg.jumpConflicts=<n>: the conflicts of a call of branch and bound before the
  // core-guided phase that assumes the objective more than one below the best solution; 0 turns
  // the jumps off
  private static final long JUMP_CONFLICTS = Long.getLong("jacop.lcg.jumpConflicts", 100);

  /** Statistics: jumps of branch and bound below the best solution that raised the lower bound. */
  public long jumpsRaised;

  /** Statistics: jumps of branch and bound below the best solution that ran out of conflicts. */
  public long jumpLimits;

  // -Djacop.lcg.jumpAfter=<n>: the solutions of one run of branch and bound after which it
  // stops for jumps; 0 turns the jumps of branch and bound off
  private static final int JUMP_AFTER = Integer.getInteger("jacop.lcg.jumpAfter", 4);

  private boolean jumping; // whether branch and bound jumps, see setJumps

  /**
   * Turns on jumps below the best solution in branch and bound ({@link #minimize}): a run that
   * finds several solutions stops for calls that assume the objective a doubling step below the
   * best solution. Each call is under an assumption, so its learnt clauses hold without it, and a
   * call that proves its step impossible raises the objective's lower bound. Free search only: the
   * calls leave the order of fixed search.
   *
   * @param on true to jump
   */
  public void setJumps(boolean on) {
    jumping = on;
  }

  private boolean jumpsArmed; // whether solutions of branch and bound may request jumps
  private boolean jumpRequested; // set when a run of branch and bound stopped for jumps
  private int runSolutions; // the streak of quick solutions of the current run of branch and bound
  private long lastSolutionConflicts; // the conflicts at the last solution of the run

  // -Djacop.lcg.jumpFast=<n>: the most conflicts after the last solution for a solution to extend
  // the streak of quick ones after which branch and bound jumps
  private static final long JUMP_FAST = Long.getLong("jacop.lcg.jumpFast", 20);
  private int jumpAfter = JUMP_AFTER; // the solutions of a run before it stops for jumps

  /**
   * Branch and bound in one search ({@link #solve}) under the limits the caller set, where a run
   * that finds {@link #JUMP_AFTER} solutions in a row, each within {@link #JUMP_FAST} conflicts of
   * the last, stops for {@link #jumps}: each improving solution otherwise costs a descent of the
   * search, and connect (Challenge 2021) took 465 solutions that each improved the best by 1 to 80.
   * When the jumps find nothing, a run needs twice as many solutions before the next ones.
   */
  private int branchAndBound() {
    if (!jumping || JUMP_AFTER <= 0 || JUMP_CONFLICTS <= 0 || objective < 0 || tree != null) {
      return solve();
    }
    while (true) {
      runSolutions = 0;
      lastSolutionConflicts = sat.conflicts;
      jumpRequested = false;
      jumpsArmed = true;
      int result;
      try {
        result = solve();
      } finally {
        jumpsArmed = false;
      }
      if (result != CdclSolver.UNKNOWN || !jumpRequested || stopRequested) {
        return result;
      }
      jumpRequested = false;
      if (sat.now() > sat.deadline()
          || sat.conflicts >= sat.conflictLimit()
          || sat.work() >= sat.workLimit()) {
        return result;
      }
      jumpRuns++;
      long before = best[objective];
      result = jumps();
      if (result != CdclSolver.UNKNOWN) {
        return result;
      }
      if (sat.now() > sat.deadline()
          || sat.conflicts >= sat.conflictLimit()
          || sat.work() >= sat.workLimit()) {
        return result;
      }
      jumpAfter = best[objective] < before ? JUMP_AFTER : Math.min(2 * jumpAfter, 1 << 20);
    }
  }

  /**
   * Calls of the solver that each end at a solution with the objective at most a step below the
   * best solution (an assumption), the step doubling from 2 while they succeed. A call that proves
   * the step impossible raises the objective's lower bound and halves the step; the jumps end when
   * a call runs out of its {@link #JUMP_CONFLICTS} conflicts or the step is back to 1.
   *
   * @return {@link CdclSolver#UNKNOWN} to go on with branch and bound, else the result of the
   *     search: SAT when the best solution is optimal
   */
  private int jumps() {
    long step = 2;
    int raised = Integer.MIN_VALUE; // the bound proved here, which the root may not show yet
    boolean saved = coreMode;
    coreMode = true; // a solution ends the call of the solver without a clause
    try {
      while (step > 1) {
        int lb = Math.max(vars[objective].min(), raised);
        if (lb >= best[objective]) {
          return CdclSolver.SAT;
        }
        int target = (int) Math.max(lb, best[objective] - step);
        long cap = sat.conflictLimit();
        sat.setConflictLimit(Math.min(cap, sat.conflicts + JUMP_CONFLICTS));
        int result;
        try {
          result = solve(-geLit(objective, target + 1));
        } finally {
          sat.setConflictLimit(cap);
        }
        if (result == CdclSolver.SAT) {
          jumpSolutions++;
          step = Math.min(2 * step, 1L << 30);
        } else if (result == CdclSolver.UNSAT) {
          if (sat.failedAssumptions().length == 0) {
            return CdclSolver.SAT; // no solution better than the best one
          }
          addProvedClause(geLit(objective, target + 1)); // objective >= target + 1
          jumpsRaised++;
          raised = target + 1;
          reportBound(target + 1L);
          step = Math.max(1, step / 2);
        } else {
          jumpLimits++;
          return CdclSolver.UNKNOWN;
        }
      }
      return CdclSolver.UNKNOWN;
    } finally {
      coreMode = saved;
    }
  }

  /** Statistics: runs of branch and bound stopped for jumps below the best solution. */
  public long jumpRuns;

  /** Statistics: solutions found by jumps below the best solution. */
  public long jumpSolutions;

  private int minimizeBeforeCores() {
    long deadline = sat.deadline();
    if (workEnd != Long.MAX_VALUE) {
      setPhaseLimits(coreDelayShare, deadline);
    } else {
      sat.setConflictLimit(Math.min(conflictCap, sat.conflicts + coreDelayBudget));
    }
    coreMode = true; // a solution ends the call of the solver without a clause
    long step = 1; // how far below the best solution the next call assumes the objective
    int streak = 0; // solutions in a row that each took at most JUMP_FAST conflicts
    int raised = Integer.MIN_VALUE; // the bound the jumps proved, which the root may not show yet
    try {
      while (true) {
        if (best != null && best[objective] <= rootMin[objective]) {
          return CdclSolver.SAT;
        }
        if (best == null) {
          int result = solve();
          if (result != CdclSolver.SAT) {
            return result;
          }
          continue;
        }
        int lb = Math.max(vars[objective].min(), raised);
        if (lb >= best[objective]) {
          return CdclSolver.SAT;
        }
        // objective <= target: one below the best solution, or a step further below it while
        // the steps succeed (jumps): connect (Challenge 2021) took 300 to 500 solutions that each
        // improved the best by 1 to 80
        if (streak < JUMP_AFTER) {
          step = 1;
        }
        int target = (int) Math.max(lb, Math.min(best[objective] - 1L, best[objective] - step));
        boolean jump = target < best[objective] - 1;
        long cap = sat.conflictLimit();
        if (jump) {
          sat.setConflictLimit(Math.min(cap, sat.conflicts + JUMP_CONFLICTS));
        }
        int result;
        long before = sat.conflicts;
        try {
          result = solve(-geLit(objective, target + 1));
        } finally {
          if (jump) {
            sat.setConflictLimit(cap);
          }
        }
        if (result == CdclSolver.SAT) {
          streak = sat.conflicts - before <= JUMP_FAST ? streak + 1 : 0;
          if (jumping && JUMP_CONFLICTS > 0 && streak >= JUMP_AFTER) {
            step = Math.min(2 * step, 1L << 30);
          }
          continue;
        }
        if (result == CdclSolver.UNSAT) {
          if (!jump || sat.failedAssumptions().length == 0) {
            // with a best solution: none is better, whether or not the bound took part
            return CdclSolver.SAT;
          }
          addProvedClause(geLit(objective, target + 1)); // objective >= target + 1
          jumpsRaised++;
          raised = target + 1;
          reportBound(target + 1L);
          step = Math.max(1, step / 2);
          continue;
        }
        if (jump
            && sat.conflicts < cap
            && sat.now() <= sat.deadline()
            && sat.work() < sat.workLimit()) {
          // the jump ran out of its conflicts: one below the best solution until the next streak
          jumpLimits++;
          step = 1;
          streak = 0;
          continue;
        }
        return result;
      }
    } finally {
      coreMode = false;
      endPhase(deadline);
    }
  }

  /**
   * Adds the clause that the objective is below its value in the best solution, if there is one.
   * Returns false when that value is the objective's smallest, so the best solution is optimal.
   */
  boolean requireBetter() {
    if (best == null) {
      return true;
    }
    int v = best[objective];
    if (v <= vars[objective].min()) {
      return false;
    }
    addProvedClause(-geLit(objective, v)); // objective <= v - 1
    return true;
  }

  // ------------------------------------------------------- proof of the core-guided phase

  /** Whether a proof is written. */
  boolean proving() {
    return proof != null;
  }

  /**
   * Adds a clause that unit propagation derives, writing it to the proof as a {@code rup} step: the
   * solver writes only the clauses it derives itself.
   *
   * @param lits the clause, DIMACS literals
   * @return false when the solver is unsatisfiable at the root
   */
  boolean addProvedClause(int... lits) {
    if (proof != null) {
      proof.lemma(proofClause(lits));
    }
    return sat.addClause(lits);
  }

  // the rup step of a clause
  private String proofClause(int... lits) {
    StringBuilder s = new StringBuilder("rup");
    for (int l : lits) {
      s.append(" 1 ").append(proofLiteral(l));
    }
    return s.append(CLAUSE_END).toString();
  }

  /** The proof's name of a DIMACS literal, with {@code ~} when negative. */
  String proofLiteral(int lit) {
    String name = proofName(Math.abs(lit));
    return lit < 0 ? "~" + name : name;
  }

  /** Names an auxiliary variable in the proof, which then defines it. */
  void nameAuxiliary(int d) {
    proofAuxiliaries.set(d);
  }

  /**
   * The id of the order line {@code [x >= v] or not [x >= v + 1]} of variable i in the proof's
   * model, or 0 when the model has no such line.
   */
  long proofChainLine(int i, int v) {
    IntDomain d = proofModelDomains[i];
    if (d == null || d.singleton() || v <= d.min() || v >= d.max() || proofChains[i] == 0) {
      return 0;
    }
    return proofChains[i] + (v - d.min() - 1);
  }

  /**
   * The ids of the model's lines {@code sum >= c} and {@code sum <= c} of an equality, for the sum
   * and constant of the given form, or null when the model does not have them.
   */
  long[] proofEquality(Constraint c, LinearForm f) {
    OpbEncoder.EqualityLine line = proofEqualities.get(c);
    if (line == null) {
      return null;
    }
    int sign = sameSum(f, line.form());
    if (sign == 0) {
      return null;
    }
    return sign > 0 ? new long[] {line.id(), line.id() + 1} : new long[] {line.id() + 1, line.id()};
  }

  // 1 when the forms are the same sum and constant, -1 when one is the other negated, else 0
  private static int sameSum(LinearForm f, LinearForm g) {
    Map<IntVar, Long> a = terms(f);
    Map<IntVar, Long> b = terms(g);
    if (a.equals(b) && f.c() == g.c()) {
      return 1;
    }
    b.replaceAll((x, w) -> -w);
    return a.equals(b) && f.c() == -g.c() ? -1 : 0;
  }

  private static Map<IntVar, Long> terms(LinearForm f) {
    Map<IntVar, Long> terms = new HashMap<>();
    for (int k = 0; k < f.vars().length; k++) {
      terms.merge(f.vars()[k], f.weights()[k], Long::sum);
    }
    terms.values().removeIf(w -> w == 0);
    return terms;
  }

  /**
   * Turns on core-guided search in {@link #minimize} when the objective is a linear sum: before
   * branch and bound, it finds unsatisfiable cores of the assumptions that each term of the sum
   * stays at its lower bound and relaxes them (OLL), raising the objective's lower bound, until it
   * proves a solution optimal, its time is up, or one call of the solver needs too many conflicts.
   *
   * @param share the share of the time left that it may take; 0 turns it off
   * @param conflicts the conflicts it may take when there is no deadline
   * @param callLimit the conflicts one call of the solver may take before it stops
   */
  public void setCoreSearch(double share, long conflicts, long callLimit) {
    coreShare = share;
    coreBudget = Math.max(1, conflicts);
    coreCallLimit = Math.max(1, callLimit);
  }

  /**
   * Lets branch and bound run first when {@link #minimize} uses core-guided search: for a share of
   * the time left, or for a number of conflicts when there is no deadline. The core-guided phase
   * starts only when this run neither proves the optimum nor shows there is no solution, and keeps
   * its best solution.
   *
   * @param share the share of the time left for branch and bound first; 0 for none
   * @param conflicts the conflicts of that run, and of the probe, when there is no deadline
   * @param probe the share of the time left for core-guided search before that run, which proves
   *     the models where cores close the gap at once; 0 for none
   */
  /**
   * Sets whether the core-guided phase of {@link #minimize} runs only when a search for a first
   * solution, for the share of the time that {@link #setCoreDelay} gives branch and bound, finds
   * none. With a solution, branch and bound keeps the time.
   *
   * @param only true to skip the core-guided phase after a solution
   */
  public void setCoresWithoutSolutionOnly(boolean only) {
    coresWithoutSolutionOnly = only;
  }

  // -Djacop.lcg.coreTrim=R: the times each core of the core-guided phase is solved again under its
  // own literals while that shrinks it; 0 = never
  private int coreTrim = Integer.getInteger("jacop.lcg.coreTrim", 3);

  /**
   * Sets how many times the core-guided phase solves each core again under its own literals while
   * that shrinks it (core trimming); 0 takes each core as the solver gives it.
   *
   * @param rounds the most calls per core, 3 by default (property {@code jacop.lcg.coreTrim})
   */
  public void setCoreTrim(int rounds) {
    coreTrim = rounds;
  }

  int coreTrim() {
    return coreTrim;
  }

  // -Djacop.lcg.coreExhaust=K: the most totalizer outputs of each relaxed core that the
  // core-guided phase tests alone (core exhaustion); 0 = never
  private int coreExhaust = Integer.getInteger("jacop.lcg.coreExhaust", 8);

  /**
   * Sets how many outputs of each new totalizer the core-guided phase assumes alone and relaxes as
   * unit cores while they are refuted (core exhaustion); the default is 8, 0 tests none.
   *
   * @param outputs the most outputs per core (property {@code jacop.lcg.coreExhaust})
   */
  public void setCoreExhaust(int outputs) {
    coreExhaust = outputs;
  }

  int coreExhaust() {
    return coreExhaust;
  }

  // -Djacop.lcg.coreExhaustPatience=P: core exhaustion stops once the first output of P cores
  // per output it proved, plus P, was not refuted; 0 = never stops
  private int coreExhaustPatience = Integer.getInteger("jacop.lcg.coreExhaustPatience", 16);

  /**
   * Sets when core exhaustion gives up: once the test of the first output of a core has failed P
   * times for each output exhaustion proved, plus P times. A failed test costs work and changes the
   * solver's phases and learnt clauses, which on some models keeps the core-guided phase from the
   * objective probes that prove the optimum. The default is 16; 0 never gives up.
   *
   * @param patience P (property {@code jacop.lcg.coreExhaustPatience})
   */
  public void setCoreExhaustPatience(int patience) {
    coreExhaustPatience = patience;
  }

  int coreExhaustPatience() {
    return coreExhaustPatience;
  }

  /**
   * Sets whether the core-guided phase of {@link #minimize} is skipped after branch and bound when
   * its probe ({@link #setCoreDelay}) stopped without a solution of its own and branch and bound
   * found one. The rest of the phase would stop the same way after a third of its time: on
   * fast-food, gt-sort and city-position it only delayed branch and bound. On by default ({@code
   * -Djacop.lcg.coreProbeSkip}).
   *
   * @param skip true to skip the phase after such a probe
   */
  public void setCoreProbeSkip(boolean skip) {
    coreProbeSkip = skip;
  }

  public void setCoreDelay(double share, long conflicts, double probe) {
    coreDelayShare = share;
    coreDelayBudget = Math.max(1, conflicts);
    coreProbeShare = probe;
  }

  /**
   * Sets the time limit of the run, from which the core-guided phase of {@link #minimize} and the
   * branch and bound before it take their shares as work ({@link CdclSolver#work}, {@link
   * #WORK_PER_MS} per millisecond), so that a run repeats with the same limit whatever the load of
   * the machine. Without it they take shares of the deadline's time left, counted as work at the
   * start of {@link #minimize}, or, without a deadline either, their budgets of conflicts. It does
   * not stop the run: the deadline does.
   *
   * @param millis the time limit in milliseconds, 0 for none
   */
  public void setTimeLimit(long millis) {
    timeLimitMillis = Math.max(0, millis);
  }

  /**
   * Returns the core-guided phase of the last {@link #minimize}, for its statistics.
   *
   * @return the phase, or null when it did not run
   */
  public CoreSearch coreSearch() {
    return coreSearch;
  }

  // ------------------------------------------------- access for the core-guided phase

  CdclSolver solver() {
    return sat;
  }

  /** The conflict limit set before {@link #minimize}, which the core-guided phase keeps. */
  long conflictCap() {
    return conflictCap;
  }

  /** The index of a variable of the store, or -1 when it is not one of the solver's variables. */
  int index(IntVar x) {
    int i = trail.id(x);
    return i >= 0 && i < vars.length && vars[i] == x ? i : -1;
  }

  IntVar variable(int i) {
    return vars[i];
  }

  /** The literal {@code [x >= v]} of variable i, for v in (root min, root max]. */
  int geLiteral(int i, int v) {
    return geLit(i, v);
  }

  /** The literal {@code [x = v]} of variable i, for v in its root domain. */
  int eqLiteral(int i, int v) {
    return eqVar(i, v);
  }

  /** Whether literal lit of variable i's atoms holds when the variable takes value v. */
  boolean holds(int lit, int i, int v) {
    int d = Math.abs(lit);
    if (litVar[d] != i) {
      throw new IllegalArgumentException(lit + " is not an atom of variable " + i);
    }
    boolean atom = litKind[d] == GE_KIND ? v >= litValue[d] : v == litValue[d];
    return atom == lit > 0;
  }

  /** The domain of variable i when the solver was made. */
  IntDomain rootDomain(int i) {
    return root[i];
  }

  /** Probes a literal at the root, see {@link CdclSolver#probe(int)}. */
  int[] probe(int lit) {
    if (rootFailed) {
      return null;
    }
    store.setReturnAfterPruning(!fullFixpoint);
    boolean returned = false;
    try {
      int[] implied = sat.probe(lit);
      returned = true;
      return implied;
    } finally {
      store.setReturnAfterPruning(false);
      // after an exception (an OutOfMemoryError in a propagator) the SAT solver is still at the
      // probe's level: releasing the transient literals it holds assigned would throw an
      // IllegalStateException that hides the exception
      if (returned) {
        notifyBacktrack(0);
      }
    }
  }

  int solveUnder(int... assumed) {
    return solve(assumed);
  }

  /** The objective's value in the best solution so far, or {@link Long#MAX_VALUE}. */
  long bestObjective() {
    return best == null ? Long.MAX_VALUE : best[objective];
  }

  /**
   * The objective value that a solution must beat: that of the best solution, here or found
   * elsewhere and given by {@link #setSharedBound}; {@link Long#MAX_VALUE} while there is none.
   */
  long boundObjective() {
    long bound = bestObjective();
    if (sharedBound != null) {
      int localShared = sharedBound.getAsInt();
      if (localShared != Integer.MAX_VALUE) {
        bound = Math.min(bound, localShared);
      }
    }
    return bound;
  }

  /**
   * Tells whether the neighbourhood runs of {@link #minimizeWithLowerBoundSearch} pause: no better
   * solution has come for {@link #setLnsStall} times the time it took to find the last one. Once
   * the best solution is optimal, the runs cannot improve it and only take time from the search
   * that proves it; a better solution from branch and bound resumes them. On java-routing trip_8_3,
   * fox-geese-corn 17, valve-network horizon20 and trains18 (MiniZinc Challenge 2021-2024) under
   * free search the optimum came within 25 s, the runs then took more than half of the time, and
   * the proof did not come in 600 s; with the pause it came in 330 to 590 s.
   */
  private boolean lnsStalled() {
    if (lnsStall <= 0) {
      return false;
    }
    long now = sat.now();
    long found = lastImprovement - minimizeStart;
    return now - lastImprovement > Math.max(lnsStallMin, (long) (lnsStall * found));
  }

  /**
   * Alternates branch and bound with objective lower-bound search: runs of branch and bound end
   * after a number of conflicts, and each is followed by a run under the assumption that the
   * objective is at its lower bound, with a share of those conflicts. When that run proves the
   * assumption impossible, the lower bound goes up by a clause; when it finds a solution, the
   * solution is optimal. The budget of conflicts grows by half at each round.
   */
  // the improving solutions after which a run of minimizeWithLowerBoundSearch stops, and whether
  // it stopped so
  private long runSolutionLimit = Long.MAX_VALUE;

  private boolean solutionStopped;

  private int minimizeWithLowerBoundSearch() {
    // neighbourhood runs alone (setLns without setLowerBoundSearch) leave the budget at 0: runs of
    // branch and bound without a conflict neither searched nor told a stop from their limit, and
    // the loop never ended
    long budget = lowerBoundBudget > 0 ? lowerBoundBudget : 1000;
    double share = lowerBoundShare;
    // before the first solution a run that neither raises the bound nor finds a solution halves the
    // share of the next one, and a raise restores it: the runs take time from the search for a
    // first
    // solution (XCSP3 IHTC-i30 found none in 600 s with the full share, base finds one after 240 s)
    double early = 1;
    while (true) {
      long before = best == null ? Long.MAX_VALUE : best[objective];
      long limit = sat.conflicts + budget;
      sat.setConflictLimit(limit);
      long start = sat.now();
      // an improving solution counts as a conflict of the run: a run whose solutions each improve
      // the best by 1 without a conflict otherwise never ends without a time limit
      runSolutionLimit = solutions + budget;
      solutionStopped = false;
      int result;
      try {
        result = branchAndBound();
      } finally {
        runSolutionLimit = Long.MAX_VALUE;
      }
      if (result != CdclSolver.UNKNOWN || sat.conflicts < limit && !solutionStopped) {
        return result; // done, or stopped by the deadline
      }
      solutionStopped = false;
      if (lns != null && best != null && lnsStalled()) {
        lnsStallSkips++;
      } else if (lns != null && best != null) {
        result = neighbourhoodRuns((long) (lnsShare * (sat.now() - start)));
        if (result != CdclSolver.UNKNOWN || sat.now() > sat.deadline()) {
          return result;
        }
      }
      if (lowerBoundShare > 0) {
        if (shaveGrowth > 1 && best != null) {
          // a round that did not improve the best solution gives the bound more of the next one
          share = best[objective] < before ? lowerBoundShare : Math.min(share * shaveGrowth, 4);
        }
        boolean noSolution = best == null;
        long raisedBefore = lowerBoundRaised;
        result = lowerBoundRun((long) (budget * share * (noSolution ? early : 1)));
        if (result != CdclSolver.UNKNOWN) {
          return result;
        }
        if (noSolution) {
          early = lowerBoundRaised > raisedBefore ? 1 : early / 2;
        }
      }
      if (sat.conflicts >= uncoredSwitch) {
        uncoredSwitch = Long.MAX_VALUE;
        uncoredBisection = true;
        return minimizeByBisection();
      }
      budget += budget / 2;
    }
  }

  /**
   * One lower-bound run of {@link #minimizeWithLowerBoundSearch}: assumes the objective at most a
   * target and, when that is impossible, raises its lower bound above the target by a clause. The
   * target is the lower bound itself, or with shaving a step above it; with shaving, the conflicts
   * a proof leaves go to the next, doubled step.
   *
   * @return {@link CdclSolver#UNKNOWN} to go on, or the result of the search when the run proved
   *     the best solution optimal or that there is none
   */
  private int lowerBoundRun(long conflicts) {
    long limit = sat.conflicts + conflicts;
    int raised = Integer.MIN_VALUE; // the bound this call proved, which the root may not show yet
    while (true) {
      // after solve the domains are those of level 0
      int lb = Math.max(vars[objective].min(), raised);
      // before the first solution the run assumes the objective at its lower bound, without
      // shaving: puzzles such as ButtonsScissors have their first solutions only near the optimum
      // and are much easier with the tightest bound (XCSP3 ButtonsScissors-00: 0.2 s with the
      // objective at most 9, the optimum, no solution in 15 s with at most 13)
      if (best == null ? lb >= vars[objective].max() : lb >= best[objective]) {
        return CdclSolver.UNKNOWN;
      }
      // objective <= target: the lower bound itself, or a step above it when shaving
      int target =
          shaving && best != null ? (int) Math.min(lb + shaveStep - 1, best[objective] - 1L) : lb;
      int lit = -geLit(objective, target + 1);
      sat.setConflictLimit(limit);
      lowerBoundRuns++;
      int result = solve(lit);
      if (result == CdclSolver.SAT) {
        return result; // a solution at the smallest value of the objective
      }
      if (result != CdclSolver.UNSAT) {
        if (sat.conflicts < limit) {
          return result; // stopped by the deadline
        }
        if (best != null) {
          shaveStep = Math.max(1, shaveStep / 2);
        }
        return CdclSolver.UNKNOWN;
      }
      if (sat.failedAssumptions().length == 0 || best != null && best[objective] <= target) {
        // no better solution at all; or the run found one within the target and then none
        // better, and every better one would be within the target too
        return result;
      }
      sat.addClause(-lit); // objective >= target + 1
      lowerBoundRaised++;
      raised = target + 1;
      reportBound(target + 1L);
      if (!shaving || best == null) {
        // before the first solution one step per round: a sum objective (XCSP3 Cargo) raised its
        // bound one by one for the whole round and found no solution
        return CdclSolver.UNKNOWN;
      }
      shaveStep = Math.min(2 * shaveStep, 1L << 30);
    }
  }

  /**
   * Dichotomic search on the objective's bound, for a thread of a portfolio that works on the lower
   * bound while others look for solutions: each probe assumes the objective at most a value between
   * its lower bound lb and the best solution ub, here or shared, at first the midpoint. A probe
   * that proves this impossible raises lb above that value by a clause; one that finds solutions
   * lowers ub, and goes on as branch and bound under the assumption. A probe that runs out of
   * conflicts tries a value nearer lb next, at half the distance, as CP-SAT's objective shaving
   * does, and at lb itself the probes get twice the conflicts. A proof moves the next value back
   * towards the midpoint. Once ub - lb is within the gap of |ub|, branch and bound takes over, with
   * its own lower-bound runs.
   *
   * <p>The probe's bound is an assumption, a decision, so every clause learnt under it holds for
   * the model under the bound of branch and bound, as the clauses of branch and bound do, and may
   * be shared; only the clause added after a proof, lb >= value + 1, depends on the probe, and it
   * is implied by the model and ub. Without a solution anywhere, branch and bound runs first, with
   * a growing budget of conflicts, until it or another thread finds one.
   *
   * @return {@link CdclSolver#UNKNOWN} when a limit stopped the search; else the result of the
   *     search as for {@link #solve}: SAT when a solution was found at the smallest value of the
   *     objective, UNSAT when no solution is better than ub
   */
  private int minimizeByBisection() {
    long budget = lowerBoundBudget > 0 ? lowerBoundBudget : 1000;
    long noSolutionBudget = budget;
    // the share of [lb, ub - 1] below the probe's value
    double fraction = 0.5;
    int raised = Integer.MIN_VALUE; // the bound proved here, which the root may not show yet
    while (true) {
      long ub = boundObjective();
      if (ub == Long.MAX_VALUE) {
        // no solution yet: branch and bound until one, here or elsewhere
        long limit = sat.conflicts + noSolutionBudget;
        sat.setConflictLimit(limit);
        int result = solve();
        sat.setConflictLimit(Long.MAX_VALUE);
        if (result != CdclSolver.UNKNOWN || sat.conflicts < limit) {
          return result; // done, or stopped by the deadline
        }
        noSolutionBudget += noSolutionBudget / 2;
        continue;
      }
      // after solve the domains are those of level 0
      long lb = Math.max(vars[objective].min(), raised);
      if (lb >= ub || (!uncoredBisection && ub - lb <= bisectGap * Math.abs((double) ub))) {
        // closed, or within the gap: branch and bound from here, which also proves lb >= ub
        return interleaved() ? minimizeWithLowerBoundSearch() : branchAndBound();
      }
      if (lb >= rootMax[objective]) {
        // the shared bound is above the objective's largest value here (another thread's solution
        // that a reduction of this store, such as covering dominance, leaves out): no probe
        return interleaved() ? minimizeWithLowerBoundSearch() : branchAndBound();
      }
      // a better solution has the objective at most hi, and the probe's atom is no constant
      long hi = Math.min(ub - 1, rootMax[objective]);
      int target = (int) Math.min(hi, lb + (long) Math.floor(fraction * (hi - lb)));
      int lit = -geLit(objective, target + 1);
      long limit = sat.conflicts + budget;
      sat.setConflictLimit(limit);
      bisectProbes++;
      int result = solve(lit);
      sat.setConflictLimit(Long.MAX_VALUE);
      if (result == CdclSolver.SAT) {
        return result; // a solution at the smallest value of the objective
      }
      if (result != CdclSolver.UNSAT) {
        if (sat.conflicts < limit) {
          return result; // stopped by the deadline
        }
        bisectLimits++;
        if (target > lb) {
          fraction /= 2;
        } else {
          budget = Math.min(2 * budget, 1L << 40);
        }
        continue;
      }
      if (sat.failedAssumptions().length == 0 || bestObjective() <= target) {
        // no better solution than ub at all; or the probe found one within its value and then
        // none better, and every better one would be within the value too
        return result;
      }
      addProvedClause(-lit); // objective >= target + 1
      bisectRaised++;
      raised = target + 1;
      reportBound(target + 1L);
      fraction = Math.min(0.5, 2 * fraction);
    }
  }

  /**
   * Tells whether the last {@link #minimize} bisected the bound of an objective that the
   * core-guided phase cannot take.
   *
   * @return true when it did
   */
  public boolean uncoredBisection() {
    return uncoredBisection;
  }

  /**
   * Sets the conflicts of branch and bound with lower-bound runs after which {@link #minimize} goes
   * to dichotomic bound search, to closure, for an objective that the core-guided phase cannot take
   * (core-guided search and lower-bound runs on, as under free search).
   *
   * @param conflicts the conflicts before the switch, 0 to bisect from the start
   */
  public void setUncoredBisectionDelay(long conflicts) {
    bisectUncoredAfter = Math.max(0, conflicts);
  }

  /**
   * Turns on dichotomic bound search in {@link #minimize} (see {@link #minimizeByBisection}), in
   * place of the core-guided phase, until the gap between the best solution and the lower bound is
   * at most the given share of the best solution.
   *
   * @param gap the relative gap at which branch and bound takes over; 0 turns it off
   */
  public void setBisection(double gap) {
    bisectGap = Math.max(0, gap);
  }

  /**
   * Runs in large neighbourhoods of the best solution for the given time: each run assumes that the
   * variables outside the neighbourhood keep their values in the best solution and stops after its
   * conflicts. The assumptions are decisions, so what the runs learn holds for every later search.
   *
   * @return {@link CdclSolver#UNKNOWN} to go on, or the result of the search when a run proved that
   *     no better solution exists (UNSAT without failed assumptions, or SAT at the objective's
   *     smallest value)
   */
  private int neighbourhoodRuns(long nanos) {
    long end = Math.min(sat.now() + nanos, sat.deadline());
    while (sat.now() < end && !stopRequested) {
      int[] fixed = lns.neighbourhood();
      int[] upper = lns.upperBounded();
      int[] assumed = new int[fixed.length + upper.length];
      int n = 0;
      for (int k : fixed) {
        int i = lnsIds[k];
        int v = lns.value(k);
        if (i >= 0 && !vars[i].singleton() && vars[i].domain.contains(v)) {
          assumed[n++] = eqVar(i, v);
        }
      }
      for (int k : upper) {
        int i = lnsIds[k];
        int v = lns.value(k);
        if (i >= 0 && !vars[i].singleton() && v >= vars[i].min() && v < vars[i].max()) {
          assumed[n++] = -geVar(i, v + 1);
        }
      }
      long before = best[objective];
      long limit = sat.conflicts + lnsConflicts;
      sat.setConflictLimit(limit);
      lnsRuns++;
      // as in a run of branch and bound, an improving solution counts as a conflict
      runSolutionLimit = solutions + lnsConflicts;
      solutionStopped = false;
      int result;
      try {
        result = solve(Arrays.copyOf(assumed, n));
      } finally {
        runSolutionLimit = Long.MAX_VALUE;
      }
      boolean improved = best[objective] < before;
      if (improved) {
        lnsImproved++;
      }
      if (result == CdclSolver.SAT
          || (result == CdclSolver.UNSAT && sat.failedAssumptions().length == 0)) {
        return result;
      }
      if (result == CdclSolver.UNKNOWN && sat.conflicts < limit && !solutionStopped) {
        // stopped by the deadline, a stop request or the work limit of the phase, not by its own
        // conflicts: the size of the neighbourhood was not too large, and the runs end. On
        // MaximumAgreementForest2-exact12 (XCSP 2026) the slow-LCG hand-over stopped LCG in its
        // runs, which went on until their share of the time ended: 7,000 runs without a conflict,
        // each counted as too large, shrank every neighbourhood to 2 variables, and free search
        // without learning went on with those (no better solution in 100 s)
        if (improved) {
          lns.outcome(AdaptiveLns.Outcome.IMPROVED);
        }
        break;
      }
      AdaptiveLns.Outcome outcome;
      if (improved) {
        outcome = AdaptiveLns.Outcome.IMPROVED;
      } else if (result == CdclSolver.UNSAT) {
        outcome = AdaptiveLns.Outcome.EXHAUSTED;
      } else {
        outcome = AdaptiveLns.Outcome.LIMIT;
      }
      lns.outcome(outcome);
    }
    sat.setConflictLimit(Long.MAX_VALUE);
    return CdclSolver.UNKNOWN;
  }

  /**
   * Pauses the neighbourhood runs of large neighbourhood search (see {@link #setLns}) while no
   * better solution has come for the given multiple of the time it took to find the last one, and
   * for at least the given time; a better solution resumes them.
   *
   * @param factor the multiple of the time to the last better solution, 0 never to pause
   * @param minMillis the shortest time without a better solution that pauses the runs, in ms
   */
  public void setLnsStall(double factor, long minMillis) {
    lnsStall = Math.max(0, factor);
    lnsStallMin = Math.max(0, minMillis) * 1_000_000L;
  }

  /**
   * Turns on large neighbourhood search in {@link #minimize}: after each run of branch and bound
   * from the first solution on, runs in neighbourhoods of the best solution take the given share of
   * the time that run took. The neighbourhoods fix their variables by assumptions.
   *
   * @param neighbourhoods the neighbourhoods, over variables of the store; null turns it off
   * @param share the time of neighbourhood runs per unit of time of branch and bound
   * @param conflicts the conflicts of one neighbourhood run
   */
  public void setLns(AdaptiveLns neighbourhoods, double share, long conflicts) {
    lns = neighbourhoods;
    lnsShare = share;
    lnsConflicts = Math.max(1, conflicts);
    if (lns != null) {
      IntVar[] xs = lns.variables();
      lnsIds = new int[xs.length];
      for (int k = 0; k < xs.length; k++) {
        lnsIds[k] = index(xs[k]);
      }
    }
  }

  /**
   * Returns the neighbourhoods of large neighbourhood search, for their statistics.
   *
   * @return the neighbourhoods, or null when it is off
   */
  public AdaptiveLns lns() {
    return lns;
  }

  /**
   * Turns on objective lower-bound search in {@link #minimize}: runs of branch and bound alternate
   * with runs that assume the objective at its lower bound, which take the given share of the
   * conflicts of the runs before them.
   *
   * @param share the conflicts of a lower-bound run per conflict of branch and bound; 0 for none
   * @param firstRun the conflicts of the first run of branch and bound, growing by half each round
   */
  public void setLowerBoundSearch(double share, long firstRun) {
    lowerBoundShare = share;
    lowerBoundBudget = Math.max(1, firstRun);
  }

  /**
   * Turns objective shaving on in the lower-bound runs of {@link #setLowerBoundSearch}: instead of
   * the objective at its lower bound, each run assumes it at most a step above the bound. A run
   * that proves the assumption impossible raises the bound by the whole step and doubles it; a run
   * that runs out of conflicts halves it. The bound then closes on the best solution by large steps
   * when the steps are easy to prove, as CP-SAT's objective shaving does.
   *
   * @param on whether to shave
   */
  public void setShaving(boolean on) {
    shaving = on;
    shaveStep = 1;
  }

  /**
   * Makes the share of conflicts that lower-bound runs get grow by the given factor after each
   * round of branch and bound that did not improve the best solution, up to four times the
   * conflicts of branch and bound; an improving round sets it back.
   *
   * @param growth the factor, 1 for a fixed share
   */
  public void setLowerBoundGrowth(double growth) {
    shaveGrowth = Math.max(1, growth);
  }

  /**
   * Sets the random seed, which changes the initial order of the variables in activity branching
   * and of the literals in the SAT solver's decisions. Set it before solving; 0 keeps the order of
   * the variables.
   *
   * @param seed the seed
   */
  public void setSeed(long seed) {
    sat.setSeed(seed);
    if (seed != 0) {
      SplittableRandom random = new SplittableRandom(seed);
      for (int i = 0; i < activity.length; i++) {
        activity[i] = random.nextDouble() * 1e-3;
      }
      rebuildHeap(heap);
      rebuildHeap(wide);
      rebuildHeap(lateHeap);
    }
  }

  /**
   * Makes a run of {@link Branching#ALTERNATE} that improved the best solution keep its turn at the
   * next restart, instead of passing it to the next way of branching.
   *
   * @param keep whether an improving run keeps its turn
   */
  public void setKeepImprovingRun(boolean keep) {
    keepImprovingRun = keep;
  }

  // literal runs per turn of Branching.ALTERNATE with an annotation, before and after a solution
  private int literalRuns = 1;
  private int literalRunsSolved = 1;

  /**
   * Sets the runs on literals in each turn of {@link Branching#ALTERNATE} under free search with an
   * annotation (the annotation, then this many literal runs, then activity branching), before and
   * after the first solution.
   *
   * @param before literal runs per turn before a solution, at least 1
   * @param solved literal runs per turn once a solution is known, at least 1
   */
  public void setLiteralRuns(int before, int solved) {
    literalRuns = Math.max(1, before);
    literalRunsSolved = Math.max(1, solved);
  }

  // conflicts without a solution after which free search drops the annotation's runs, 0 for never
  private long annotationDrop;
  private boolean annotationDropped;

  /**
   * Makes free search with an annotation drop the annotation's runs when this many conflicts found
   * no solution: from then on {@link Branching#ALTERNATE} takes turns of the literals and of
   * activity branching only, as without an annotation. The runs of a fixed order that fails to
   * reach a solution also hold back the other turns: on amaze2 (first_fail on the path successors,
   * indomain_min) the literal runs of the rotation spent 417,000 conflicts in 300 s without a
   * solution, while the same rotation without the annotation finds one after about 200,000
   * conflicts in all.
   *
   * @param conflicts the conflicts without a solution, 0 for never
   */
  public void setAnnotationDrop(long conflicts) {
    annotationDrop = conflicts;
  }

  /**
   * Tells whether free search dropped the annotation's runs (see {@link #setAnnotationDrop}).
   *
   * @return true once they were dropped
   */
  public boolean annotationDropped() {
    return annotationDropped;
  }

  /**
   * Sets how decisions are made outside the runs of the annotation. Set it before solving.
   *
   * @param branching the branching
   */
  public void setBranching(Branching branching) {
    this.branching = branching;
    activityBranching = branching == Branching.ACTIVITY;
  }

  /**
   * Sets whether the store runs to its fixpoint before the clauses propagate again (the default),
   * or returns to the clauses after each pruning constraint. Set it before solving.
   *
   * @param fullFixpoint true for the store's fixpoint
   */
  public void setFullFixpoint(boolean fullFixpoint) {
    this.fullFixpoint = fullFixpoint;
  }

  /**
   * Returns whether the store runs to its fixpoint before the clauses propagate again.
   *
   * @return see {@link #setFullFixpoint}
   */
  public boolean fullFixpoint() {
    return fullFixpoint;
  }

  /**
   * Sets whether activity branching decides the 0/1 variables first, before any other variable is
   * decided, as CP-SAT's default search does, or takes all variables in one order of activity. The
   * default is the first, unless the system property {@code jacop.lcg.booleansFirst} is false. Set
   * it before solving.
   *
   * @param booleansFirst true for the 0/1 variables first
   */
  public void setBooleansFirst(boolean booleansFirst) {
    if (booleansFirst == split) {
      return;
    }
    split = booleansFirst;
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] != null && !late[i] && (heap.contains(i) || wide.contains(i))) {
        (heap.contains(i) ? heap : wide).remove(i);
        heapOf(i).insert(i);
      }
    }
  }

  /**
   * Sets whether the runs of activity branching take turns at restarts with and without the 0/1
   * variables first (see {@link #setBooleansFirst}), starting with the current setting. Neither
   * order is better on most models, and the one that is differs between models of one kind. Set it
   * before solving.
   *
   * @param turns true for turns
   */
  public void setBooleansFirstTurns(boolean turns) {
    booleansFirstTurns = turns;
  }

  /**
   * Sets whether the runs of activity branching take turns at restarts with and without the 0/1
   * variables first (see {@link #setBooleansFirstTurns}) only until the first solution, and then go
   * back to the order set by {@link #setBooleansFirst}. Deciding every 0/1 variable first can make
   * a first solution out of reach: on the traveling tournament (XCSP 2024, 24 to 40 teams) the
   * home/away pattern of the whole season and tens of thousands of half-reified Booleans are
   * decided before any opponent, and no solution came in 600 s; in turns the first one comes in 30
   * to 90 s. The turns start only after the given number of conflicts without a solution, so that a
   * model whose first solution comes soon keeps its search. Set it before solving.
   *
   * @param turns true for turns until the first solution
   * @param afterConflicts the conflicts without a solution before the first turn
   */
  public void setBooleansFirstTurnsUntilSolution(boolean turns, long afterConflicts) {
    booleansFirstTurnsUntilSolution = turns;
    booleansFirstTurnsAfter = afterConflicts;
    splitAtStart = split;
  }

  /**
   * Returns whether activity branching decides the 0/1 variables first.
   *
   * @return true for the 0/1 variables first
   */
  public boolean booleansFirst() {
    return split;
  }

  /**
   * Sets the model's search annotation as the branching. Under fixed search every run follows it;
   * under free search the runs alternate between it and the activity of the variables, starting
   * with it. When it has fixed all its variables, the activity completes the assignment.
   *
   * @param select the annotation's variable and value selection, or null for none
   * @param free true for free search
   */
  public void setAnnotation(SelectChoicePoint<? extends Var> select, boolean free) {
    annotation = select;
    freeSearch = free;
    annotationRun = select != null;
    if (annotationRun && branching == Branching.ALTERNATE) {
      activityBranching = true;
    }
    // fixed search reads the activity order only once the annotation has fixed its variables
    boolean lazy = select != null && !free && LAZY_ORDER;
    for (VarHeap h : new VarHeap[] {heap, wide, lateHeap}) {
      h.setLazy(lazy);
    }
    sat.setLazyOrder(select != null && !free);
    applyShrink(select != null && !free);
    applyAnnotationChrono();
  }

  /**
   * Sets when the runs that follow the annotation (or the default branching of free search)
   * backtrack one level after a conflict instead of backjumping ({@link
   * CdclSolver#setLazyChronoLimit}). Such a run decides its variables in a fixed order, so after a
   * backjump it takes again every decision between the backjump level and the conflict: on
   * gardner_dinner, whose learnt clauses join the deepest level with one 17 to 66 levels up, 2,242
   * decisions for 90 conflicts, against 266 nodes without learning and 175 decisions with one-level
   * backtracking (193 with the FlatZinc default limit of 10). Shorter backjumps are kept, as in
   * Nadel and Ryvchin's rule with its threshold lowered from 100: with first_fail they reorder the
   * decisions after the asserted literal, and backtracking one level on every conflict found no
   * solution of 2026 orthorio challenge_12 in 600 s (backjumps up to 10 levels: 95 at 300 s, as
   * develop-5.0). Runs of activity branching or of the solver's own decisions keep backjumping,
   * which reorders their decisions.
   *
   * @param limit the backjump length above which the annotation's runs backtrack one level, 0 for
   *     always, or a negative number for never
   */
  public void setAnnotationChrono(int limit) {
    annotationChrono = limit;
    applyAnnotationChrono();
  }

  private void applyAnnotationChrono() {
    sat.setLazyChronoLimit(annotation != null && annotationRun ? annotationChrono : -1);
  }

  /**
   * Sets a selection that starts the runs of activity branching under fixed search with restarts
   * (see {@link #setFixedRestarts}): its decisions come first in those runs, and activity branching
   * takes over when it gives none. A selection that follows the solution of the linear relaxation
   * gives those runs the relaxation's values, which the model's annotation may not find (the
   * annotation of concert-hall-cap rejects every offer first). Set it before solving.
   *
   * @param select the selection, or null for none
   */
  public void setActivityGuide(SelectChoicePoint<? extends Var> select) {
    activityGuide = select;
  }

  /**
   * Sets restarts under fixed search (an annotation set with free false). Without them the solver
   * never restarts, so its learnt clauses prune but never reorder the search. With them the solver
   * restarts on its own schedule; each run follows the annotation (REPLAY) or the runs take turns
   * between the annotation and activity branching (ALTERNATE). In every run activity branching
   * completes the assignment once the annotation has fixed its variables. Set it before solving.
   *
   * @param mode how runs branch, or OFF for no restarts
   * @param afterSolution true to restart only once a first solution is found
   */
  public void setFixedRestarts(FixedRestarts mode, boolean afterSolution) {
    fixedRestarts = mode;
    restartsAfterSolution = mode != FixedRestarts.OFF && afterSolution;
    sat.setRestarts(mode != FixedRestarts.OFF && !afterSolution);
  }

  /**
   * Adds a clause over 0/1 variables: one of the positive variables is 1 or one of the negative
   * ones is 0. It goes to the SAT solver as a clause of {@code [x >= 1]} literals, so it is
   * propagated and explained by the solver itself. Add clauses before solving.
   *
   * @param positive variables of which one may be 1
   * @param negative variables of which one may be 0
   */
  public void addClause(IntVar[] positive, IntVar[] negative) {
    if (proof != null) {
      proofClauses.add(new IntVar[][] {positive.clone(), negative.clone()});
    }
    List<Integer> clause = new ArrayList<>();
    for (int sign = 1; sign >= -1; sign -= 2) {
      for (IntVar x : sign > 0 ? positive : negative) {
        int i = trail.id(x);
        if (rootMin[i] < 0 || rootMax[i] > 1) {
          throw new IllegalArgumentException(x + " is not a 0/1 variable");
        }
        if (root[i].singleton()) {
          if (rootMin[i] == (sign > 0 ? 1 : 0)) {
            return; // satisfied at the root
          }
          continue; // false at the root
        }
        clause.add(sign * geLit(i, 1));
      }
    }
    if (clause.isEmpty() || !sat.addClause(clause.stream().mapToInt(Integer::intValue).toArray())) {
      rootFailed = true;
      clauseFailedAtRoot = true;
    }
  }

  /**
   * Whether layered-graph constraints (regular, mdd) become clauses of the solver in place of their
   * propagation and explanations by cuts of the graph; the system property {@code
   * jacop.lcg.graphClauses} turns it off.
   */
  private static final boolean GRAPH_CLAUSES =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.graphClauses", "true"));

  private boolean graphClauses = GRAPH_CLAUSES;

  // the bytes the clauses of layered graphs may take, or -1 for their share of the heap
  private long graphClauseBudget = -1;

  /**
   * The share of the heap that the clauses of layered graphs may take, {@code
   * jacop.lcg.graphClauses.heapShare}; graphs past it are propagated and explained by cuts.
   */
  static final double GRAPH_CLAUSES_HEAP_SHARE =
      Double.parseDouble(System.getProperty("jacop.lcg.graphClauses.heapShare", "0.125"));

  // The bytes that a described edge or node of a layered graph takes in the solver once it is
  // clauses, at most: a literal with its solver arrays and watches, and up to four clauses.
  // MagicSquare-mdd-10
  // (XCSP 2023), 22 diagrams of 201,000 edges and nodes, took about 2 GB.
  private static final long GRAPH_CLAUSE_BYTES = 400;

  // The bytes of the clauses of a graph once they are counted (graphClauseBytes): per new
  // literal, per clause and per literal of a clause. Most graphs take far less than
  // GRAPH_CLAUSE_BYTES per edge: the edges between two nodes are one arc, and an arc that is the
  // only one into its target or out of its source has no literal. The 17 regular constraints of
  // pentominoes 04 (MiniZinc Challenge 2020) describe 3.6 million edges and nodes and became
  // 296,000 literals and 1.08 million clauses of 8.5 million literals, 169 MB, not the 1.46 GB
  // that bound gives, so at 10 GB of heap two of them were left to cut explanations, which took
  // 95 % of the time: 348 s instead of 5 s.
  private static final long GRAPH_LITERAL_BYTES = 192;

  private static final long GRAPH_CLAUSE_HEADER_BYTES = 48;

  private static final long GRAPH_CLAUSE_LITERAL_BYTES = 8;

  /** Statistics: layered-graph constraints left as propagators because their clauses do not fit. */
  public long graphConstraintsTooLarge;

  /** Whether {@link #encodeGraphs} ran. */
  private boolean graphsEncoded;

  /** The layered-graph constraints {@link #encodeGraphs} removed from the store. */
  private final List<LayeredGraphConstraint> encodedGraphs = new ArrayList<>();

  /**
   * Sets whether layered-graph constraints (regular, mdd) become clauses of the solver, before it
   * starts; on by default.
   *
   * @param on true for clauses, false to propagate and explain the constraints themselves
   */
  public void setGraphClauses(boolean on) {
    graphClauses = on;
  }

  /**
   * Sets the bytes that the clauses of layered graphs may take in all, in place of {@code
   * jacop.lcg.graphClauses.heapShare} of the heap, before the solver starts.
   *
   * @param bytes the bytes
   */
  void setGraphClauseBudget(long bytes) {
    graphClauseBudget = bytes;
  }

  /** Statistics: layered-graph constraints given to the solver as clauses. */
  public long graphConstraintsEncoded;

  /** Statistics: clauses implied by constraints ({@link ImpliedClauses}) given to the solver. */
  public long impliedClauses;

  /**
   * Whether the clauses of a layered graph fit in the bytes left for them: at once when its
   * described size times {@link #GRAPH_CLAUSE_BYTES} fits, otherwise by counting its clauses,
   * unless a graph not larger than this one was counted and did not fit.
   *
   * @param g the graph
   * @param left the bytes left for the clauses of graphs
   * @param misfit the described size of the smallest graph counted that did not fit
   * @return true when its clauses fit
   */
  private static boolean graphFits(LayeredGraphConstraint g, long left, long misfit) {
    long size = g.describedSize();
    if (size <= left / GRAPH_CLAUSE_BYTES) {
      return true;
    }
    if (size >= misfit) {
      return false;
    }
    CountingClauses counted = new CountingClauses(null);
    counted.limit = left;
    try {
      return !g.encodeClauses(counted) || counted.bytes() <= left;
    } catch (OverBudget _) {
      return false;
    }
  }

  /** Ends the counting of the clauses of a graph once they no longer fit. */
  private static final class OverBudget extends RuntimeException {
    private static final long serialVersionUID = 1L;

    OverBudget() {
      super(null, null, false, false);
    }
  }

  /**
   * Counts the literals and clauses a constraint gives, and passes them on to a model, or with no
   * model only counts them (its literals then stand for nothing).
   */
  private static final class CountingClauses implements ClauseModel {
    private final ClauseModel model;
    private long literals;
    private long clauses;
    private long clauseLiterals;
    private int next;
    // counting only, the bytes past which counting stops
    private long limit = Long.MAX_VALUE;

    CountingClauses(ClauseModel model) {
      this.model = model;
    }

    CountingClauses reset() {
      literals = 0;
      clauses = 0;
      clauseLiterals = 0;
      return this;
    }

    // the bytes the counted literals and clauses take in the solver
    long bytes() {
      return literals * GRAPH_LITERAL_BYTES
          + clauses * GRAPH_CLAUSE_HEADER_BYTES
          + clauseLiterals * GRAPH_CLAUSE_LITERAL_BYTES;
    }

    @Override
    public int newLiteral() {
      literals++;
      return model != null ? model.newLiteral() : fresh();
    }

    @Override
    public int valueLiteral(IntVar x, int v) {
      // a value's literal exists without the clauses; counting, each use stands for a new one
      return model != null ? model.valueLiteral(x, v) : fresh();
    }

    // a literal different from every one given before, away from the constants of the encodings
    private int fresh() {
      if (next == Integer.MAX_VALUE / 2) {
        next = 0;
      }
      return ++next;
    }

    @Override
    public void clause(int[] literals, int size) {
      clauses++;
      clauseLiterals += size;
      if (model != null) {
        model.clause(literals, size);
      } else if (bytes() > limit) {
        throw new OverBudget();
      }
    }
  }

  // the kinds of encodings, the first counts of encodingCounts()
  private static final String[] ENCODINGS = {"graph", "table", "shaped", "counter", "clauses"};

  private long[] encodingCounts() {
    return new long[] {
      graphConstraintsEncoded,
      tablesAsClauses,
      clauseShapedConstraints,
      defaultCounters,
      constraintsAsClauses,
      constraintClauses,
      sat.numVars()
    };
  }

  // prints how a constraint was encoded as clauses, or that one left a propagator made variables
  private void traceEncoding(Constraint c, long[] before) {
    long[] after = encodingCounts();
    String name = c.getClass().getSimpleName();
    for (int k = 0; k < ENCODINGS.length; k++) {
      if (after[k] > before[k]) {
        RucopTrace.line(
            "%% ENC "
                + name
                + " "
                + ENCODINGS[k]
                + " "
                + (after[5] - before[5])
                + " "
                + sat.numVars());
        return;
      }
    }
    if (after[6] != before[6]) {
      RucopTrace.line("%% ENCX " + name + " " + sat.numVars());
    }
  }

  /**
   * Gives the solver every layered-graph constraint of the store as clauses ({@link
   * LayeredGraphConstraint#encodeClauses}) and removes the constraint from the store. Unit
   * propagation over the clauses is domain consistent, as the constraint is, and explains itself:
   * explaining by cuts of the graph made the conflicts of regular-heavy models slow and their
   * clauses long. Constraints with {@link ImpliedClauses} add theirs here too and stay in the
   * store. Neither under a proof, whose model has no auxiliary variables and no implied clauses.
   */
  private void encodeGraphs() {
    if (graphsEncoded) {
      return;
    }
    // past the deadline the constraints stay propagators until a later call, under a later
    // deadline (the slices of LCG next to free search): reading the constraints of a large model
    // takes seconds (steelmillslab bench_19_5: 1.4 s past -t 10 s)
    if (pastDeadline()) {
      return;
    }
    graphsEncoded = true;
    if (proof != null || rootFailed) {
      return;
    }
    ClauseModel model =
        new ClauseModel() {
          @Override
          public int newLiteral() {
            return newAuxiliary();
          }

          @Override
          public int valueLiteral(IntVar x, int v) {
            return eqVar(trail.id(x), v);
          }

          @Override
          public void clause(int[] literals, int size) {
            if (!rootFailed && !sat.addClause(Arrays.copyOf(literals, size))) {
              rootFailed = true;
              clauseFailedAtRoot = true;
            }
          }
        };
    boolean propagatorLeft = false;
    // the bytes the clauses of the graphs may take in all, those they take, and the described
    // size of the smallest graph whose counted clauses did not fit
    long graphBudget =
        graphClauseBudget >= 0
            ? graphClauseBudget
            : (long) (GRAPH_CLAUSES_HEAP_SHARE * Runtime.getRuntime().maxMemory());
    long graphBytes = 0;
    long graphMisfit = Long.MAX_VALUE;
    CountingClauses counted = new CountingClauses(model);
    objectiveTerms = objectiveTerms();
    permutationOnly = permutationOnlyVariables();
    if (pastDeadline()) {
      graphsEncoded = false;
      return;
    }
    if (RucopTrace.ENCODINGS) {
      RucopTrace.line("%% ENC level " + store.level);
    }
    for (Constraint c : store.getConstraints()) {
      long[] before = RucopTrace.ENCODINGS ? encodingCounts() : null;
      if (graphClauses
          && c instanceof LayeredGraphConstraint g
          && !graphFits(g, graphBudget - graphBytes, graphMisfit)) {
        // too large to be clauses: WordDesign2-words-mdd-025 (XCSP 2023) has 300 diagrams of 2.4
        // million edges and nodes
        graphMisfit = Math.min(graphMisfit, g.describedSize());
        graphConstraintsTooLarge++;
        propagatorLeft = true;
      } else if (graphClauses
          && c instanceof LayeredGraphConstraint g
          && g.encodeClauses(counted.reset())) {
        graphBytes += counted.bytes();
        g.removeConstraint();
        encodedGraphs.add(g);
        graphConstraintsEncoded++;
      } else if (!"none".equals(tableMode)
          && c.getClass() == HybridTable.class
          && encodeTable((HybridTable) c)) {
        tablesAsClauses++;
      } else if (booleanTables
          && c.getClass() == HybridTable.class
          && encodeBooleanTable((HybridTable) c)) {
        tablesAsClauses++;
        booleanTablesAsClauses++;
      } else if (compressedTables
          && c.getClass() == HybridTable.class
          && encodeCompressedTable((HybridTable) c)) {
        tablesAsClauses++;
        compressedTablesAsClauses++;
      } else if (clauseShaped && encodeClauseShaped(c)) {
        constraintsAsClauses++;
        clauseShapedConstraints++;
      } else if ((clauseCandidate(c) || permutationCandidate(c)) && encodeAsClauses(c)) {
        constraintsAsClauses++;
        if (c instanceof Alldistinct) {
          permutationsAsClauses++;
        }
      } else if (gccCandidate(c) && encodeAsClauses(c)) {
        constraintsAsClauses++;
        gccsAsClauses++;
      } else if (!LAZY_COUNTERS && defaultCounter(c) && encodeAsCounter(c)) {
        defaultCounters++;
        constraintsAsClauses++;
      } else {
        propagatorLeft = true;
        if (LAZY_COUNTERS && defaultCounter(c)) {
          lazyCounters.put(c, new int[1]);
        }
        if (c instanceof ImpliedClauses i && !rootFailed) {
          impliedClauses += i.impliedClauses(model);
        }
      }
      if (RucopTrace.ENCODINGS) {
        traceEncoding(c, before);
      }
    }
    if (PURE_CLAUSE_LITERALS
        && freeSearch
        && branching == Branching.ALTERNATE
        && annotation != null
        && !propagatorLeft
        && allBinary()) {
      // every constraint became clauses and every variable is 0/1: the model is a CNF, and the
      // turns of the annotation (or dom/wdeg) and of activity branching only make slower SAT
      // decisions. Nonograms at 600 s, two seeds: 2026 hard_03 53-56 s instead of 388 s and
      // unsolved, 2013 dom_14 4-22 s instead of 79-129 s; 19 of 58 runs faster, 1 slower. Not with
      // wider domains: pentominoes, whose regular constraints become clauses too, lost up to 4x
      branching = Branching.LITERALS;
      annotation = null;
      annotationRun = false;
      activityBranching = false;
      pureClauses = true;
      applyAnnotationChrono();
    }
    impactTies();
  }

  /**
   * Whether ties between variables of equal activity, in the activity heaps of the model's
   * variables and of the solver's literals, go to the variable of greater impact ({@code
   * jacop.lcg.impactTies}, off), see {@link #impactTies}. Off, the shapes of the heaps break them;
   * they follow the order in which the variables and the literals were made, which no longer
   * depends on the variables' names (the store's map of names keeps the order the variables were
   * made in). On the MiniZinc Challenge wide-quick set at 240 s (2026-12-23), on top of that order:
   * total time 0.993 with default options, 1.085 with -f (open-stacks, steelmillslab, mapping and
   * evm slower; celar graph11 at 3,088 instead of 187,340), so it is opt-in.
   */
  static final boolean IMPACT_TIES =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.impactTies", FALSE));

  /** The most root probes for {@link #IMPACT_TIES} ({@code jacop.lcg.impactProbes}, 4096). */
  static final long IMPACT_PROBES = Long.getLong("jacop.lcg.impactProbes", 4096L);

  // per variable (by trail id): its rank among the ties of equal activity, once the impacts are
  // probed; null before, or when the ties are left to the heaps
  private long[] tieRank;

  /** Statistics: the root probes made to rank the variables for the activity ties. */
  public long impactTieProbes;

  /**
   * Ranks the variables for the ties of equal activity, once the encodings are made. Without a rank
   * a tie goes to the shape of the heap, which follows the order in which the variables and the
   * literals were made, and that order follows walks over hash maps keyed by the variables' names:
   * renaming the variables changed the search (issue #1020). The rank goes to the greater impact of
   * Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint Programming", CP
   * 2004, LNCS 3258, pp. 557-571; {@link Impacts}), probed at the root, an estimate quantised to
   * 2^-20 so that rounding does not decide; then to the variable in more constraints ({@code
   * sizeConstraintsOriginal}); then to the store order, the Boolean variables after the store's in
   * the order they were made. A literal's key is its variable's rank, then its kind, then its
   * value; the auxiliary literals of the encodings come last, in the order they were made. Probing
   * stops after {@link #IMPACT_PROBES} probes, not after a time, so that a run repeats, and the
   * probes are not counted on the solver's clock (the store's consistency calls).
   */
  private void impactTies() {
    if (!IMPACT_TIES || tieRank != null) {
      return;
    }
    int n = vars.length;
    // the store's variables in store order, then the Boolean variables, which are not in the
    // store's array, in the order the store's map of names holds them, the order they were made in
    // (a LinkedHashMap), then any other variable of the solver by trail id
    List<IntVar> order = new ArrayList<>();
    boolean[] listed = new boolean[n];
    for (int k = 0; k < store.size(); k++) {
      if (store.vars[k] instanceof IntVar x) {
        list(x, order, listed);
      }
    }
    for (Var v : store.variablesHashMap.values()) {
      if (v instanceof BooleanVar b) {
        list(b, order, listed);
      }
    }
    for (int i = 0; i < n; i++) {
      if (vars[i] != null && !listed[i]) {
        listed[i] = true;
        order.add(vars[i]);
      }
    }
    List<IntVar> open = new ArrayList<>();
    for (IntVar x : order) {
      if (!x.singleton()) {
        open.add(x);
      }
    }
    Impacts impacts = new Impacts(open.toArray(new IntVar[0]));
    impacts.setProbeBudget(Long.MAX_VALUE / 2_000_000L);
    impacts.setProbeLimit(IMPACT_PROBES);
    // the probes are no work of the search: on short time limits they alone would make the slow-LCG
    // checks give way before the first conflict
    long calls = store.numberConsistencyCalls;
    impacts.probeRoot(store);
    store.numberConsistencyCalls = calls;
    impactTieProbes = impacts.probes;
    int m = open.size();
    long[] quantised = new long[m];
    int[] degree = new int[m];
    Integer[] byTie = new Integer[m];
    for (int k = 0; k < m; k++) {
      quantised[k] = Math.round(impacts.estimate(open.get(k)) * 1048576.0d);
      degree[k] = open.get(k).sizeConstraintsOriginal();
      byTie[k] = k;
    }
    Arrays.sort(
        byTie,
        (a, b) -> {
          if (quantised[a] != quantised[b]) {
            return Long.compare(quantised[a], quantised[b]);
          }
          if (degree[a] != degree[b]) {
            return Integer.compare(degree[b], degree[a]);
          }
          return Integer.compare(a, b);
        });
    long[] rank = new long[n];
    Arrays.fill(rank, Long.MAX_VALUE);
    for (int r = 0; r < m; r++) {
      rank[trail.id(open.get(byTie[r]))] = r;
    }
    // the fixed variables after the open ones, in store order
    long next = m;
    for (IntVar x : order) {
      int i = trail.id(x);
      if (rank[i] == Long.MAX_VALUE) {
        rank[i] = next++;
      }
    }
    for (int i = 0; i < n; i++) {
      if (rank[i] == Long.MAX_VALUE) {
        rank[i] = next++;
      }
    }
    if (RucopTrace.IMPACT_TIES) {
      for (int r = 0; r < m; r++) {
        int k = byTie[r];
        IntVar x = open.get(k);
        RucopTrace.line(
            String.format(
                "%%%% TIE %d %s %d %d %d..%d %d",
                r, x.id(), quantised[k], degree[k], x.min(), x.max(), x.getSize()));
      }
      RucopTrace.line("%% TIE probes=" + impacts.probes + " failed=" + impacts.failedProbes);
    }
    tieRank = rank;
    heap.setTieKeys(rank);
    wide.setTieKeys(rank);
    lateHeap.setTieKeys(rank);
    sat.useTieKeys();
    for (int d = 1; d <= sat.numVars(); d++) {
      sat.setTieKey(d, literalTieKey(d));
    }
  }

  // adds a variable of the solver to the order, once
  private void list(IntVar x, List<IntVar> order, boolean[] listed) {
    int i = trail.id(x);
    if (i < vars.length && vars[i] == x && !listed[i]) {
      listed[i] = true;
      order.add(x);
    }
  }

  // the tie key of a literal: its variable's rank, its kind, its value; an auxiliary literal last,
  // in the order the literals were made
  private long literalTieKey(int d) {
    int i = d < litVar.length ? litVar[d] : -1;
    if (i < 0 || i >= tieRank.length) {
      return (((long) tieRank.length + 1) << 36) | d;
    }
    return (tieRank[i] << 36)
        | ((litKind[d] & 0xFL) << 32)
        | ((litValue[d] + 0x80000000L) & 0xFFFFFFFFL);
  }

  /**
   * The most clauses per unfixed variable of a linear constraint over 0/1 variables that becomes
   * clauses over its own literals in place of its propagator ({@link ClauseShape}), {@code
   * jacop.lcg.clauseShaped}; 0 keeps every such constraint a propagator. The default 2 takes the
   * clauses ({@code sum l >= 1}, {@code sum l <= n - 1}, {@code x <= y}, {@code y -> l1 or ... or
   * ln} as {@code sum l - y >= 0}), the implications of a conjunction ({@code n x <= y1 + ... +
   * yn}) and the at most one constraints of up to five literals. A propagator of such a constraint
   * explains every pruning and wakes on every change of its variables; unit propagation over the
   * clauses is the same pruning at the cost of two watched literals, and a model that becomes a CNF
   * is searched by the SAT solver's decisions ({@link #encodeGraphs}). On the PB competition's
   * vdw_k4_l4_n360 (van der Waerden numbers, 85680 clauses as at most 3 of 4, 360 exactly one of 4)
   * a first solution takes 6 s instead of more than 240 s.
   */
  static final int CLAUSE_SHAPED = Integer.getInteger("jacop.lcg.clauseShaped", 2);

  private boolean clauseShaped = CLAUSE_SHAPED > 0;

  /**
   * Sets whether small linear constraints over 0/1 variables that are a few clauses become those
   * clauses ({@link #CLAUSE_SHAPED}), before the solver starts.
   *
   * @param on true for clauses
   */
  public void setClauseShaped(boolean on) {
    clauseShaped = on && CLAUSE_SHAPED > 0;
  }

  /** Statistics: linear constraints over 0/1 variables given to the solver as their clauses. */
  public long clauseShapedConstraints;

  // the clauses of a linear constraint over 0/1 variables that is at most CLAUSE_SHAPED clauses per
  // unfixed variable over its own literals: sum w x REL c as sum a l >= k with a > 0
  private boolean encodeClauseShaped(Constraint c) {
    LinearForm f = LinearForms.of(c);
    if (f == null || f.relation() == LinearForm.NE || !argumentsFit(c)) {
      return false;
    }
    int n = 0;
    long rest = f.c();
    for (int i = 0; i < f.vars().length; i++) {
      IntVar x = f.vars()[i];
      IntDomain d = root[trail.id(x)];
      if (f.weights()[i] == 0) {
        continue;
      }
      if (d.singleton()) {
        rest -= f.weights()[i] * d.min();
      } else if (d.min() != 0 || d.max() != 1) {
        return false;
      } else {
        n++;
      }
    }
    if (n == 0) {
      return false;
    }
    long[] w = new long[n];
    int[] l = new int[n];
    java.util.Set<Integer> seen = new java.util.HashSet<>();
    int k = 0;
    for (int i = 0; i < f.vars().length; i++) {
      IntVar x = f.vars()[i];
      int id = trail.id(x);
      if (f.weights()[i] != 0 && !root[id].singleton()) {
        if (!seen.add(id)) {
          return false; // a variable twice
        }
        w[k] = f.weights()[i];
        l[k++] = geLit(id, 1);
      }
    }
    int cap = CLAUSE_SHAPED * n;
    List<int[]> cs = new ArrayList<>();
    if (f.relation() != LinearForm.LE && !geClauses(w, l, rest, cap, cs)) {
      return false;
    }
    if (f.relation() != LinearForm.GE && !geClauses(negate(w), l, -rest, cap - cs.size(), cs)) {
      return false;
    }
    return addEncoded(c, cs);
  }

  // the clauses of sum w l >= k into out, at most cap of them; false when there are more
  private static boolean geClauses(long[] w, int[] l, long k, int cap, List<int[]> out) {
    long[] a = new long[w.length];
    int[] lit = new int[w.length];
    long rhs = k;
    for (int i = 0; i < w.length; i++) {
      if (w[i] > 0) {
        a[i] = w[i];
        lit[i] = l[i];
      } else {
        // w x = -w (1 - x) + w = a ~x - a
        a[i] = -w[i];
        lit[i] = -l[i];
        rhs += a[i];
      }
    }
    List<int[]> cs = ClauseShape.clauses(a, lit, rhs, cap);
    if (cs == null || cs.stream().anyMatch(cl -> cl.length == 0)) {
      return false; // more clauses than the cap, or a constraint that fails at the root
    }
    out.addAll(cs);
    return true;
  }

  private static long[] negate(long[] w) {
    long[] n = new long[w.length];
    for (int i = 0; i < w.length; i++) {
      n[i] = -w[i];
    }
    return n;
  }

  /**
   * The classes of small constraints that become clauses of the solver in place of their
   * propagators ({@link ClauseEncoder}): a comma-separated list of simple class names, "all" or
   * "none", by the system property {@code jacop.lcg.clauses}.
   */
  static final String CLAUSE_CLASSES = System.getProperty("jacop.lcg.clauses", "none");

  /** The most clauses one constraint may become, {@code jacop.lcg.clauses.limit}. */
  static final int CLAUSE_LIMIT = Integer.getInteger("jacop.lcg.clauses.limit", 256);

  /** The most values a variable of such a constraint may have, {@code jacop.lcg.clauses.dom}. */
  static final int CLAUSE_DOM = Integer.getInteger("jacop.lcg.clauses.dom", 64);

  /** Prints each constraint tried as clauses, {@code jacop.lcg.clauses.debug}. */
  static final boolean CLAUSE_DEBUG = Boolean.getBoolean("jacop.lcg.clauses.debug");

  /**
   * The most clauses of a sum of 0/1 variables (with at most one other variable) outside a
   * reification, which becomes a unary counter, {@code jacop.lcg.clauses.counter}.
   */
  static final int CLAUSE_COUNTER = Integer.getInteger("jacop.lcg.clauses.counter", 20000);

  /** The most unfixed 0/1 variables of such a sum, {@code jacop.lcg.clauses.boolArity}. */
  static final int CLAUSE_BOOL_ARITY = Integer.getInteger("jacop.lcg.clauses.boolArity", 256);

  private static final java.util.Set<String> CLAUSE_SET =
      new java.util.HashSet<>(Arrays.asList(CLAUSE_CLASSES.split(",")));

  /** Statistics: constraints given to the solver as clauses by {@link ClauseEncoder}. */
  public long constraintsAsClauses;

  /** Statistics: clauses of those constraints. */
  public long constraintClauses;

  /** The constraints removed from the store as clauses, put back by {@link #release}. */
  private final List<Constraint> encodedConstraints = new ArrayList<>();

  private ClauseEncoder clauseEncoder;

  /** The classes "counter" in {@code jacop.lcg.clauses} gives to the unary counter alone. */
  private static final java.util.Set<String> COUNTER_CLASSES =
      java.util.Set.of(
          "LinearInt",
          "SumBool",
          "LinearBool",
          "SumInt",
          "Count",
          "CountBounds",
          "AtMost",
          "AtLeast");

  private boolean counterOnly(Constraint c) {
    String name = c.getClass().getSimpleName();
    return CLAUSE_SET.contains("counter")
        && COUNTER_CLASSES.contains(name)
        && !"all".equals(CLAUSE_CLASSES)
        && !CLAUSE_SET.contains(name);
  }

  /**
   * Whether small counting constraints over 0/1 terms outside a reification (sums of 0/1 variables,
   * counts of a value, the counts of global_cardinality) become unary counters by default, {@code
   * jacop.lcg.counters} (lazy unless set to eager or false). A propagator explains a count by the
   * literals of the variables only, so every learnt clause restates whole counts; the counter's
   * literals {@code [sum of the first i terms >= j]} let learnt clauses state partial counts, as
   * the auxiliary variables of a SAT encoding do (Abio and Stuckey, Conflict directed lazy
   * decomposition, CP 2012; Abio, Nieuwenhuis, Oliveras, Rodriguez-Carbonell and Stuckey, To encode
   * or to propagate? The best choice for each constraint in SAT, CP 2013). On the XCSP
   * EFPA-4-5-4-11 the proof takes 0.81 million conflicts instead of 2.6 million.
   */
  static final boolean COUNTERS =
      !FALSE.equals(System.getProperty("jacop.lcg.counters")) && !"all".equals(CLAUSE_CLASSES);

  /** The most clauses of one such counting constraint, {@code jacop.lcg.counters.limit}. */
  static final int COUNTERS_LIMIT = Integer.getInteger("jacop.lcg.counters.limit", 4000);

  /** The classes whose small instances become counters by default ({@link #COUNTERS}). */
  private static final java.util.Set<String> DEFAULT_COUNTER_CLASSES =
      java.util.Set.of(
          System.getProperty(
                  "jacop.lcg.counters.classes",
                  "SumBool,LinearBool,Count,CountBounds,CountValues,CountValuesBounds,AtMost,AtLeast")
              .split(","));

  private ClauseEncoder counterEncoder;

  /**
   * Whether the counting constraints of {@link #COUNTERS} stay propagators until their explanations
   * take part in {@link #LAZY_USES} conflicts, and become counters at the next restart (lazy
   * decomposition, Abio and Stuckey, Conflict directed lazy decomposition, CP 2012). The default;
   * {@code jacop.lcg.counters=eager} encodes them all before search. Eager counters slow down
   * models whose counts rarely take part in conflicts (mondoku 12-12-8 9 s to 14 s, cryptanalysis
   * kb128 obj11 28 s to 34 s), lazy ones keep their time.
   */
  static final boolean LAZY_COUNTERS = !"eager".equals(System.getProperty("jacop.lcg.counters"));

  /** The explanations of a lazy counter after which it becomes clauses. */
  static final int LAZY_USES = Integer.getInteger("jacop.lcg.counters.uses", 100);

  // the lazy counters still propagators, with the number of their explanations, in the order of
  // the store (constraints use identity hash codes, so the order does not depend on them)
  private final Map<Constraint, int[]> lazyCounters = new LinkedHashMap<>();

  /** Statistics: lazy counters that became clauses. */
  public long lazyCountersEncoded;

  private int lazyUses = LAZY_USES;

  /**
   * Sets the number of explanations after which a lazy counter becomes clauses ({@link
   * #LAZY_COUNTERS}); before solving.
   *
   * @param uses the explanations, at least 1
   */
  public void setLazyCounterUses(int uses) {
    lazyUses = Math.max(1, uses);
  }

  private void useCounter(Constraint c) {
    if (!lazyCounters.isEmpty()) {
      int[] uses = lazyCounters.get(c);
      if (uses != null) {
        uses[0]++;
      }
    }
  }

  // at a restart at the base level: the active lazy counters become clauses, added as structural
  // clauses, and their propagators are removed at this level, below which search never goes
  private void decomposeActiveCounters() {
    if (proof != null || rootFailed || failed) {
      return;
    }
    Iterator<Map.Entry<Constraint, int[]>> it = lazyCounters.entrySet().iterator();
    while (it.hasNext()) {
      Map.Entry<Constraint, int[]> e = it.next();
      if (e.getValue()[0] >= lazyUses) {
        it.remove();
        decomposeCounter(e.getKey());
      }
    }
  }

  private void decomposeCounter(Constraint c) {
    if (c.isEntailed() || !counterFits(c)) {
      return;
    }
    if (counterEncoder == null) {
      counterEncoder = new ClauseEncoder(solverLiterals(), CLAUSE_LIMIT, COUNTERS_LIMIT);
    }
    List<int[]> cs = counterEncoder.encode(c, true);
    if (cs != null) {
      structural.addAll(cs);
      constraintClauses += cs.size();
      c.removeConstraint();
      encodedConstraints.add(c);
      lazyCountersEncoded++;
      defaultCounters++;
    }
  }

  /** Statistics: counting constraints that became unary counters by default. */
  public long defaultCounters;

  /**
   * Whether a closed global cardinality with fixed counts ({@code CountValuesBounds}, the counts
   * add up to the number of variables) over variables of at most {@link #GCC_DOM} values becomes
   * clauses before search, with the larger limit of {@code jacop.lcg.clauses.counter}, by the
   * system property {@code jacop.lcg.gccClauses} (default true). It is a sequential counter per
   * counted value, so a learnt clause can state partial counts (Abio and Stuckey, CP 2012; Abio,
   * Nieuwenhuis, Oliveras, Rodriguez-Carbonell and Stuckey, CP 2013). A default counter is limited
   * to {@link #COUNTERS_LIMIT} clauses for the whole constraint and is encoded lazily; a rostering
   * GCC counts each of its few values over many days and needs more (XCSP 2025
   * RotatingRostering-052-2-3: 7 GCCs over 52 variables of 4 values, about 9,900 clauses each,
   * unknown at 600 s as propagators, unsatisfiable in about 10 s as clauses).
   */
  static final boolean GCC_CLAUSES = !FALSE.equals(System.getProperty("jacop.lcg.gccClauses"));

  /** The most values of a variable of such a GCC, {@code jacop.lcg.gccClauses.dom}. */
  static final int GCC_DOM = Integer.getInteger("jacop.lcg.gccClauses.dom", 4);

  /** Statistics: global cardinalities given to the solver as clauses by {@link #GCC_CLAUSES}. */
  public long gccsAsClauses;

  private boolean gccCandidate(Constraint c) {
    if (!GCC_CLAUSES
        || !COUNTERS
        || c.getClass() != org.jacop.constraints.CountValuesBounds.class
        || CLAUSE_SET.contains(c.getClass().getSimpleName())
        || !argumentsFit(c)) {
      return false;
    }
    // a closed GCC: every variable takes one of the counted values, each a fixed number of times
    // (the days of a rotating roster); an open one, such as the shifts of a rotating workforce
    // with free days off, searches slower as clauses (RotatingWorkforce2-100-00 16 s to unknown)
    org.jacop.constraints.CountValuesBounds gcc = (org.jacop.constraints.CountValuesBounds) c;
    long total = 0;
    for (int[] b : gcc.countBounds()) {
      total += b[1];
    }
    if (!gcc.fixedCounts() || total != gcc.listLength()) {
      return false;
    }
    for (org.jacop.core.Var v : c.arguments()) {
      if (v.getSize() > GCC_DOM) {
        return false;
      }
    }
    return true;
  }

  private boolean defaultCounter(Constraint c) {
    return COUNTERS
        && DEFAULT_COUNTER_CLASSES.contains(c.getClass().getSimpleName())
        && !CLAUSE_SET.contains(c.getClass().getSimpleName())
        && argumentsFit(c);
  }

  /**
   * The variables of the objective's definition (the objective and the terms of a linear form over
   * it), or an empty set. A constraint over them stays a propagator: the core-guided phase and the
   * LP read the definitions of the objective's terms from the store, such as {@code b <=> x = c} of
   * a term b (spot5 28 loses its at-most-one groups and its proof when they are clauses).
   */
  private java.util.Set<IntVar> objectiveTerms() {
    if ("none".equals(CLAUSE_CLASSES)
        && !COUNTERS
        && ("none".equals(tableMode) && !compressedTables && !booleanTables
            || !TABLE_OBJECTIVE_TERMS)) {
      return java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    }
    return objectiveDefinition();
  }

  /**
   * The objective and the terms of the linear forms that define it, whatever the clause settings:
   * the objective's sum, then the definitions of its terms that are defined once more.
   */
  private java.util.Set<IntVar> objectiveDefinition() {
    java.util.Set<IntVar> terms = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    if (clauseObjective == null) {
      return terms;
    }
    terms.add(clauseObjective);
    List<LinearForm> forms = new ArrayList<>();
    for (Constraint c : store.getConstraints()) {
      LinearForm f = LinearForms.of(c);
      if (f != null && f.relation() == LinearForm.EQ) {
        forms.add(f);
      }
    }
    // the objective's sum, then the definitions of its terms that are defined once more (blocks
    // of a split sum, y = b of bool2int), as the core phase follows them
    Map<IntVar, Integer> occurs = new IdentityHashMap<>();
    for (LinearForm f : forms) {
      for (IntVar x : f.vars()) {
        occurs.merge(x, 1, Integer::sum);
      }
    }
    java.util.Set<IntVar> last = java.util.Set.of(clauseObjective);
    for (int round = 0; !last.isEmpty() && round < 4; round++) {
      java.util.Set<IntVar> added = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
      for (LinearForm f : forms) {
        boolean follow = false;
        for (IntVar x : f.vars()) {
          follow |= last.contains(x) && (round == 0 || occurs.get(x) <= 2);
        }
        if (follow) {
          for (IntVar x : f.vars()) {
            if (terms.add(x)) {
              added.add(x);
            }
          }
        }
      }
      last = added;
    }
    return terms;
  }

  private java.util.Set<IntVar> objectiveTerms = java.util.Set.of();

  /** The objective of {@link #minimize}, known when its terms are left out of the clauses. */
  private IntVar clauseObjective;

  /**
   * Whether permutations become clauses, the system property {@code jacop.lcg.alldiffClauses} (true
   * by default).
   */
  static final boolean ALLDIFF_CLAUSES =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.alldiffClauses", "true"));

  /**
   * Whether a permutation over terms of the objective's sum may become clauses too, the system
   * property {@code jacop.lcg.alldiffClauses.objective}: the linear forms that define the objective
   * from its terms (the objective's sum and the blocks of a split sum, see {@link
   * #objectiveDefinition}) then do not count as other constraints of its variables. The 25x25
   * sudokus of sudoku_opt (MiniZinc Challenge 2022), whose objective is a signed sum of all cells,
   * otherwise keep their 75 all different propagators.
   */
  static final boolean ALLDIFF_OBJ =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.alldiffClauses.objective", "true"));

  /** Statistics: all different constraints over permutations given to the solver as clauses. */
  public long permutationsAsClauses;

  /**
   * Whether a domain consistent all different constraint is a permutation, as many variables as
   * values, with few enough clauses ({@link ClauseEncoder#ALLDIFF_LIMIT}) to become clauses in
   * place of its propagator, as CP-SAT expands a permutation into exactly-one constraints over the
   * literals [x = v] (Lynce and Ouaknine, "Sudoku as a SAT problem", ISAIM 2006, the extended
   * encoding). Unit propagation over them finds the values each variable must take and the
   * variables each value must go to, though not the larger Hall sets the propagator finds; each
   * step is a clause of the solver, with no explanation to build. On the 25x25 sudokus of Gecode's
   * examples, under their fixed search, the solver makes about twice as many conflicts a second and
   * searches trees of about the same size.
   */
  private boolean permutationCandidate(Constraint c) {
    if (!ALLDIFF_CLAUSES || !isPermutation(c)) {
      return false;
    }
    for (Var v : c.arguments()) {
      if (!v.singleton() && !permutationOnly.contains(v)) {
        return false;
      }
    }
    return true;
  }

  // whether the deadline of the solver has passed
  private boolean pastDeadline() {
    return sat.now() > sat.deadline();
  }

  /** The variables whose only constraints are permutations, see {@link #permutationCandidate}. */
  private java.util.Set<Var> permutationOnly = java.util.Set.of();

  /**
   * The unfixed variables of permutations that are in no other constraint of the store (the linear
   * relaxation aside, which only relaxes the others).
   */
  private java.util.Set<Var> permutationOnlyVariables() {
    if (!ALLDIFF_CLAUSES) {
      return java.util.Set.of();
    }
    java.util.Set<IntVar> definition = ALLDIFF_OBJ ? objectiveDefinition() : java.util.Set.of();
    java.util.Set<Var> in = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    java.util.Set<Var> other = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    for (Constraint c : store.getConstraints()) {
      if (c instanceof LinearRelaxation || definesObjective(c, definition)) {
        continue;
      }
      boolean permutation = isPermutation(c);
      for (Var v : c.arguments()) {
        if (!v.singleton()) {
          (permutation ? in : other).add(v);
        }
      }
    }
    in.removeAll(other);
    return in;
  }

  /**
   * Whether a constraint is a linear form that defines the objective from its terms, with {@link
   * #ALLDIFF_OBJ}: an equation over variables of the objective's definition only.
   */
  private boolean definesObjective(Constraint c, java.util.Set<IntVar> definition) {
    if (!ALLDIFF_OBJ || clauseObjective == null) {
      return false;
    }
    LinearForm f = LinearForms.of(c);
    return f != null
        && f.relation() == LinearForm.EQ
        && definition.containsAll(Arrays.asList(f.vars()));
  }

  /** Whether a constraint is a domain consistent all different over as many values as variables. */
  private boolean isPermutation(Constraint c) {
    if (c.getClass() != Alldistinct.class) {
      return false;
    }
    java.util.Set<Var> list = c.arguments();
    IntervalDomain union = new IntervalDomain();
    for (Var v : list) {
      IntVar x = (IntVar) v;
      if (x == clauseObjective || !ALLDIFF_OBJ && objectiveTerms.contains(x)) {
        return false;
      }
      if (!x.singleton() && (trail.id(x) < 0 || trail.id(x) >= vars.length)) {
        return false;
      }
      union = (IntervalDomain) union.union(x.dom());
      if (union.getSize() > list.size()) {
        return false;
      }
    }
    return union.getSize() == list.size();
  }

  private boolean clauseCandidate(Constraint c) {
    if ("none".equals(CLAUSE_CLASSES)
        || !("all".equals(CLAUSE_CLASSES)
            || CLAUSE_SET.contains(c.getClass().getSimpleName())
            || counterOnly(c))) {
      return false;
    }
    return argumentsFit(c);
  }

  // the variables of a constraint the encoder may take: no objective term, small enough domains
  private boolean argumentsFit(Constraint c) {
    int arity = 0;
    int wide = 0;
    for (org.jacop.core.Var v : c.arguments()) {
      if (!(v instanceof IntVar x) || objectiveTerms.contains(x)) {
        return false;
      }
      if (!x.singleton()) {
        arity++;
        if (trail.id(x) >= vars.length || x.getSize() > CLAUSE_BOOL_ARITY + 1) {
          return false;
        }
        if (x.getSize() > CLAUSE_DOM) {
          wide++;
        }
      }
    }
    // one variable wider than the limit, such as the count of a counter; the encoder's own limits
    // decide the rest
    return wide <= 1 && arity <= CLAUSE_BOOL_ARITY && (wide == 0 || arity > 2);
  }

  /** The literals of this solver, as {@link ClauseEncoder} asks for them. */
  private ClauseEncoder.Literals solverLiterals() {
    return new ClauseEncoder.Literals() {
      @Override
      public int atLeast(IntVar x, int v) {
        return geLit(trail.id(x), v);
      }

      @Override
      public int valueLiteral(IntVar x, int v) {
        return eqVar(trail.id(x), v);
      }

      @Override
      public int auxiliary() {
        return newAuxiliary();
      }

      @Override
      public IntDomain root(IntVar x) {
        return x.dom();
      }
    };
  }

  private boolean encodeAsClauses(Constraint c) {
    if (clauseEncoder == null) {
      clauseEncoder = new ClauseEncoder(solverLiterals(), CLAUSE_LIMIT, CLAUSE_COUNTER);
    }
    return addEncoded(c, clauseEncoder.encode(c, counterOnly(c)));
  }

  private boolean encodeAsCounter(Constraint c) {
    if (!counterFits(c)) {
      return false;
    }
    if (counterEncoder == null) {
      counterEncoder = new ClauseEncoder(solverLiterals(), CLAUSE_LIMIT, COUNTERS_LIMIT);
    }
    return addEncoded(c, counterEncoder.encode(c, true));
  }

  // a dry run of the counter encoding on literals that are only numbers: an encoding over the
  // limit is rejected only after it made some literals, which would stay in the solver unused
  // and change its search (EFPA-3-8-8-08: 8272 auxiliary variables and 24 % more conflicts)
  private ClauseEncoder dryEncoder;

  private final Map<IntVar, Map<Integer, Integer>> dryAtoms = new IdentityHashMap<>();

  private int dryNext;

  private boolean counterFits(Constraint c) {
    if (dryEncoder == null) {
      dryEncoder =
          new ClauseEncoder(
              new ClauseEncoder.Literals() {
                @Override
                public int atLeast(IntVar x, int v) {
                  return dryAtoms
                      .computeIfAbsent(x, k -> new HashMap<>())
                      .computeIfAbsent(2 * v, k -> ++dryNext);
                }

                @Override
                public int valueLiteral(IntVar x, int v) {
                  return dryAtoms
                      .computeIfAbsent(x, k -> new HashMap<>())
                      .computeIfAbsent(2 * v + 1, k -> ++dryNext);
                }

                @Override
                public int auxiliary() {
                  return ++dryNext;
                }

                @Override
                public IntDomain root(IntVar x) {
                  return x.dom();
                }
              },
              CLAUSE_LIMIT,
              COUNTERS_LIMIT);
    }
    dryAtoms.clear();
    dryNext = 0;
    return dryEncoder.encode(c, true) != null;
  }

  // gives the clauses of an encoded constraint to the solver and takes the constraint out
  private boolean addEncoded(Constraint c, List<int[]> cs) {
    if (CLAUSE_DEBUG) {
      String s = c.toString();
      System.out.println(
          "% clauses "
              + (cs == null ? "rejected " : cs.size() + " ")
              + (s.length() > 300 ? s.substring(0, 300) : s));
    }
    if (cs == null) {
      return false;
    }
    for (int[] cl : cs) {
      constraintClauses++;
      if (!rootFailed && !sat.addClause(cl)) {
        rootFailed = true;
        clauseFailedAtRoot = true;
      }
    }
    c.removeConstraint();
    encodedConstraints.add(c);
    return true;
  }

  /**
   * Which tables ({@link HybridTable} without restrictions between columns) become clauses of the
   * solver in place of their propagator and its explanations, by the system property {@code
   * jacop.lcg.tableClauses}: "none" (default), "support" for the support encoding with a literal
   * per tuple (Bacchus, CP 2007: unit propagation is domain consistent), or "direct", which writes
   * a table of two unfixed columns as the support clauses of its values instead, [x = v] implies
   * one of the values of y that a tuple pairs with v (Gent, ECAI 2002), with no literal per tuple,
   * and the other tables as "support"; "binary" writes only the tables of two unfixed columns, as
   * "direct" does.
   */
  static final String TABLE_CLAUSES = System.getProperty("jacop.lcg.tableClauses", "none");

  private String tableMode = TABLE_CLAUSES;

  /**
   * Sets which tables become clauses, before the solver starts: "none", "support" or "direct" (see
   * {@link #TABLE_CLAUSES}).
   *
   * @param mode the mode
   */
  public void setTableClauses(String mode) {
    tableMode = mode;
  }

  /**
   * Whether a table over the objective's definition (see {@link #objectiveTerms}) keeps its
   * propagator, {@code jacop.lcg.tableClauses.objectiveTerms} (default true): the core-guided phase
   * and the LP read those definitions from the store.
   */
  static final boolean TABLE_OBJECTIVE_TERMS =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.tableClauses.objectiveTerms", "true"));

  /** The most clauses of one table, {@code jacop.lcg.tableClauses.limit}. */
  static final int TABLE_LIMIT = Integer.getInteger("jacop.lcg.tableClauses.limit", 5000);

  /** The most values of a column of such a table, {@code jacop.lcg.tableClauses.dom}. */
  static final int TABLE_DOM = Integer.getInteger("jacop.lcg.tableClauses.dom", 64);

  /** The most tuples of such a table, {@code jacop.lcg.tableClauses.tuples}. */
  static final int TABLE_TUPLES = Integer.getInteger("jacop.lcg.tableClauses.tuples", 100);

  /** Prints each table tried as clauses, {@code jacop.lcg.tableClauses.debug}. */
  static final boolean TABLE_DEBUG = Boolean.getBoolean("jacop.lcg.tableClauses.debug");

  /** Statistics: tables given to the solver as clauses. */
  public long tablesAsClauses;

  /** Statistics: clauses of those tables. */
  public long tableClauses;

  /** Statistics: literals per tuple of those tables. */
  public long tableTupleLiterals;

  private ClauseEncoder tableEncoder;

  /** The literal [x = v] of a value of x's domain, as an order literal when x has two values. */
  private int valueLit(int i, int v) {
    IntDomain d = vars[i].dom();
    if (d.getSize() == 2) {
      int ge = geLit(i, d.max());
      return v == d.max() ? ge : -ge;
    }
    return eqVar(i, v);
  }

  private static String freeDomains(HybridTable t) {
    StringBuilder b = new StringBuilder();
    for (int k = 0; k < t.columnCount(); k++) {
      if (!t.column(k).singleton()) {
        b.append(t.column(k).getSize()).append(',');
      }
    }
    return b.toString();
  }

  private boolean encodeTable(HybridTable t) {
    int arity = t.columnCount();
    int tuples = t.tupleCount();
    if (tuples > TABLE_TUPLES || t.hasColumnRestrictions()) {
      return false;
    }
    int[] free = new int[arity];
    int nFree = 0;
    for (int k = 0; k < arity; k++) {
      IntVar x = t.column(k);
      if (!x.singleton()) {
        if (trail.id(x) >= vars.length
            || x.getSize() > TABLE_DOM
            || TABLE_OBJECTIVE_TERMS && objectiveTerms.contains(x)) {
          return false;
        }
        free[nFree++] = k;
      }
    }
    if (nFree < 2) {
      return false;
    }
    List<int[]> cs;
    long aux = auxiliaryVariables;
    if (nFree > 2 && "binary".equals(tableMode)) {
      return false;
    }
    if (nFree == 2 && !"support".equals(tableMode)) {
      cs = directTable(t, free[0], free[1]);
    } else {
      if (tableEncoder == null) {
        tableEncoder = new ClauseEncoder(solverLiterals(), TABLE_LIMIT);
      }
      cs = tableEncoder.encode(t);
    }
    if (TABLE_DEBUG) {
      System.out.println(
          "% table clauses "
              + (cs == null ? "rejected" : cs.size())
              + " arity "
              + arity
              + " free "
              + nFree
              + " tuples "
              + tuples
              + " doms "
              + freeDomains(t));
    }
    return addTableClauses(t, cs, aux);
  }

  /**
   * Gives the clauses of an encoded table to the solver in place of its propagator.
   *
   * @param t the table
   * @param cs its clauses, or null when it was not encoded
   * @param aux the number of auxiliary variables before the encoding
   * @return whether the table became clauses
   */
  private boolean addTableClauses(HybridTable t, List<int[]> cs, long aux) {
    if (cs == null) {
      return false;
    }
    tableTupleLiterals += auxiliaryVariables - aux;
    for (int[] cl : cs) {
      tableClauses++;
      if (!rootFailed && !sat.addClause(cl)) {
        rootFailed = true;
        clauseFailedAtRoot = true;
      }
    }
    t.removeConstraint();
    encodedConstraints.add(t);
    return true;
  }

  /**
   * Whether a table that is not written as clauses by {@link #TABLE_CLAUSES} is written as the
   * clauses of its compressed form when compression shrinks it to a few tuples, {@code
   * jacop.lcg.tableClauses.compressed}. CP-SAT does the same in presolve (cp_model_expand.cc:
   * tuples are merged into tuples of value sets first, then each compressed tuple gets one
   * literal). A table posted as tuples of values (frame axioms such as PegSolitaire's 140-tuple
   * move tables) wakes its propagator on every literal of its columns, while most wake-ups prune
   * nothing; as clauses only the watched literals are visited. The plain tuples are too many to
   * encode, the compressed ones are not.
   */
  static final boolean COMPRESSED_TABLES =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.tableClauses.compressed", "true"));

  private boolean compressedTables = COMPRESSED_TABLES;

  /**
   * Sets whether tables that compress well become clauses, before the solver starts (see {@link
   * #COMPRESSED_TABLES}).
   *
   * @param on true to write them as clauses
   */
  public void setCompressedTableClauses(boolean on) {
    compressedTables = on;
  }

  /** The most tuples of a compressed table written as clauses, {@code ...compressed.tuples}. */
  static final int COMPRESSED_TUPLES =
      Integer.getInteger("jacop.lcg.tableClauses.compressed.tuples", 16);

  /**
   * The least ratio of plain to compressed tuples for a table written as clauses, {@code
   * ...compressed.ratio}: a table that compresses little stays a propagator.
   */
  static final int COMPRESSED_RATIO =
      Integer.getInteger("jacop.lcg.tableClauses.compressed.ratio", 4);

  /** The most values of a column of a compressed table, {@code ...compressed.dom}. */
  static final int COMPRESSED_DOM =
      Integer.getInteger("jacop.lcg.tableClauses.compressed.dom", 256);

  /** The most tuples of a plain table that is tried for compression (the cost of compressing). */
  static final int COMPRESSED_INPUT =
      Integer.getInteger("jacop.lcg.tableClauses.compressed.input", 4096);

  /** Statistics: tables written as clauses of their compressed form. */
  public long compressedTablesAsClauses;

  /**
   * Whether a table over these variables becomes clauses of its compressed form under LCG, by the
   * rules LCG uses to write compressed tables as clauses on the current domains, so that the
   * FlatZinc front end can keep it a {@link HybridTable} instead of a propagator LCG does not
   * encode (BinaryBitTable).
   *
   * @param x the variables of the table
   * @param tuples its tuples
   * @return true if it would be written as clauses
   */
  public static boolean compressedTableClauses(IntVar[] x, int[][] tuples) {
    if (!COMPRESSED_TABLES
        || tuples.length < COMPRESSED_RATIO
        || tuples.length > COMPRESSED_INPUT) {
      return false;
    }
    int free = 0;
    for (IntVar v : x) {
      if (v.getSize() > COMPRESSED_DOM) {
        return false;
      }
      if (!v.singleton()) {
        free++;
      }
    }
    if (free < 2) {
      return false;
    }
    List<int[]> plain = new ArrayList<>();
    for (int[] t : tuples) {
      boolean valid = true;
      for (int k = 0; k < x.length && valid; k++) {
        valid = x[k].domain.contains(t[k]);
      }
      if (valid) {
        plain.add(t);
      }
    }
    if (plain.size() < COMPRESSED_RATIO) {
      return false;
    }
    org.jacop.constraints.table.Restriction[][] compressed =
        org.jacop.constraints.table.TableCompressor.compress(x, plain.toArray(new int[0][]), true);
    return compressed != null
        && compressed.length <= COMPRESSED_TUPLES
        && (long) compressed.length * COMPRESSED_RATIO <= plain.size();
  }

  /**
   * Writes a table of plain tuples as the support clauses of its compressed form when that has at
   * most {@link #COMPRESSED_TUPLES} tuples and at most 1/{@link #COMPRESSED_RATIO} of the plain
   * ones (the tuples are first reduced to those valid on the root domains).
   */
  private boolean encodeCompressedTable(HybridTable t) {
    int arity = t.columnCount();
    int tuples = t.tupleCount();
    if (tuples < COMPRESSED_RATIO || tuples > COMPRESSED_INPUT || t.hasColumnRestrictions()) {
      return false;
    }
    IntVar[] x = new IntVar[arity];
    int nFree = 0;
    int[] free = new int[arity];
    for (int k = 0; k < arity; k++) {
      x[k] = t.column(k);
      if (!x[k].singleton()) {
        free[nFree] = k;
        if (trail.id(x[k]) >= vars.length
            || x[k].getSize() > COMPRESSED_DOM
            || TABLE_OBJECTIVE_TERMS && objectiveTerms.contains(x[k])) {
          return false;
        }
        nFree++;
      }
    }
    if (nFree < 2) {
      return false;
    }
    int[][] plain = t.validPlainTuples();
    if (plain == null || plain.length < COMPRESSED_RATIO) {
      return false;
    }
    org.jacop.constraints.table.Restriction[][] compressed =
        org.jacop.constraints.table.TableCompressor.compress(x, plain, true);
    if (compressed == null
        || compressed.length > COMPRESSED_TUPLES
        || (long) compressed.length * COMPRESSED_RATIO > plain.length) {
      return false;
    }
    if (tableEncoder == null) {
      tableEncoder = new ClauseEncoder(solverLiterals(), TABLE_LIMIT);
    }
    long aux = auxiliaryVariables;
    // two unfixed columns: the support clauses of their values, with no literal per tuple
    List<int[]> cs =
        nFree == 2
            ? directTable(t, free[0], free[1])
            : tableEncoder.encode(new HybridTable(x, compressed, false));
    if (TABLE_DEBUG) {
      System.out.println(
          "% compressed table clauses "
              + (cs == null ? "rejected" : cs.size())
              + " arity "
              + arity
              + " free "
              + nFree
              + " tuples "
              + tuples
              + " valid "
              + plain.length
              + " compressed "
              + compressed.length
              + " doms "
              + freeDomains(t));
    }
    return addTableClauses(t, cs, aux);
  }

  /**
   * The support clauses of a table with two unfixed columns a and b: for each value v of either,
   * [x_a = v] implies one of the values of x_b in a tuple with v that accepts the fixed columns.
   */
  private List<int[]> directTable(HybridTable t, int a, int b) {
    int arity = t.columnCount();
    IntVar xa = t.column(a);
    IntVar xb = t.column(b);
    int[] va = xa.dom().toIntArray();
    int[] vb = xb.dom().toIntArray();
    boolean[][] pair = new boolean[va.length][vb.length];
    for (int u = 0; u < t.tupleCount(); u++) {
      boolean live = true;
      for (int k = 0; k < arity && live; k++) {
        IntVar x = t.column(k);
        live = k == a || k == b || t.cellAccepts(u, k, x.value());
      }
      if (!live) {
        continue;
      }
      for (int p = 0; p < va.length; p++) {
        if (t.cellAccepts(u, a, va[p])) {
          for (int q = 0; q < vb.length; q++) {
            if (t.cellAccepts(u, b, vb[q])) {
              pair[p][q] = true;
            }
          }
        }
      }
    }
    int ia = trail.id(xa);
    int ib = trail.id(xb);
    List<int[]> cs = new ArrayList<>(va.length + vb.length);
    int[] buf = new int[1 + Math.max(va.length, vb.length)];
    for (int p = 0; p < va.length; p++) {
      int n = 0;
      buf[n++] = -valueLit(ia, va[p]);
      for (int q = 0; q < vb.length; q++) {
        if (pair[p][q]) {
          buf[n++] = valueLit(ib, vb[q]);
        }
      }
      if (n <= vb.length) {
        cs.add(Arrays.copyOf(buf, n));
      }
    }
    for (int q = 0; q < vb.length; q++) {
      int n = 0;
      buf[n++] = -valueLit(ib, vb[q]);
      for (int p = 0; p < va.length; p++) {
        if (pair[p][q]) {
          buf[n++] = valueLit(ia, va[p]);
        }
      }
      if (n <= va.length) {
        cs.add(Arrays.copyOf(buf, n));
      }
    }
    return cs;
  }

  /**
   * Whether a table whose unfixed columns all have two values is written as the clauses of all
   * prime implicates of its relation, {@code jacop.lcg.tableClauses.boolean}. Unit propagation on
   * all prime implicates of a Boolean function is domain consistent (an implied literal l under a
   * partial assignment a makes the clause (not a or l) an implicate, and a prime implicate inside
   * it is unit under a), with no literal per tuple: the forbidden points are grouped into the
   * largest cubes by Quine-McCluskey (Quine, Amer. Math. Monthly 59, 1952; McCluskey, Bell Syst.
   * Tech. J. 35, 1956) and each prime cube becomes the clause that excludes it. Differential
   * cryptanalysis models (XCSP 2022 DC-rijndael) post thousands of such tables over their
   * difference bits, whose propagators made LCG run a few hundred conflicts per second.
   */
  static final boolean BOOLEAN_TABLES =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.tableClauses.boolean", "true"));

  private boolean booleanTables = BOOLEAN_TABLES;

  /**
   * Sets whether tables over two-valued columns become the clauses of their prime implicates,
   * before the solver starts (see {@link #BOOLEAN_TABLES}).
   *
   * @param on true to write them as clauses
   */
  public void setBooleanTableClauses(boolean on) {
    booleanTables = on;
  }

  /** The most unfixed columns of a table written as prime implicates, {@code ...boolean.arity}. */
  static final int BOOLEAN_ARITY = Integer.getInteger("jacop.lcg.tableClauses.boolean.arity", 12);

  /** The most prime implicates of such a table, {@code ...boolean.limit}. */
  static final int BOOLEAN_LIMIT = Integer.getInteger("jacop.lcg.tableClauses.boolean.limit", 512);

  /**
   * Statistics: tables over two-valued columns written as the clauses of their prime implicates.
   */
  public long booleanTablesAsClauses;

  /**
   * Writes a table whose unfixed columns all have two values as the clauses of the prime implicates
   * of its relation on those columns (see {@link #BOOLEAN_TABLES}).
   */
  private boolean encodeBooleanTable(HybridTable t) {
    int arity = t.columnCount();
    if (t.hasColumnRestrictions()) {
      return false;
    }
    int[] freeColumns = new int[arity];
    int nFree = 0;
    for (int k = 0; k < arity; k++) {
      IntVar x = t.column(k);
      if (!x.singleton()) {
        if (x.getSize() != 2
            || nFree == BOOLEAN_ARITY
            || trail.id(x) >= vars.length
            || TABLE_OBJECTIVE_TERMS && objectiveTerms.contains(x)) {
          return false;
        }
        freeColumns[nFree++] = k;
      }
    }
    if (nFree < 2) {
      return false;
    }
    int[] lo = new int[nFree];
    int[] hi = new int[nFree];
    for (int j = 0; j < nFree; j++) {
      lo[j] = t.column(freeColumns[j]).min();
      hi[j] = t.column(freeColumns[j]).max();
    }
    int points = 1 << nFree;
    boolean[] allowed = new boolean[points];
    boolean[] accepts0 = new boolean[nFree];
    boolean[] accepts1 = new boolean[nFree];
    for (int u = 0; u < t.tupleCount(); u++) {
      boolean live = true;
      for (int k = 0; k < arity && live; k++) {
        IntVar x = t.column(k);
        live = !x.singleton() || t.cellAccepts(u, k, x.value());
      }
      for (int j = 0; j < nFree && live; j++) {
        accepts0[j] = t.cellAccepts(u, freeColumns[j], lo[j]);
        accepts1[j] = t.cellAccepts(u, freeColumns[j], hi[j]);
        live = accepts0[j] || accepts1[j];
      }
      if (live) {
        markPoints(allowed, accepts0, accepts1, 0, 0);
      }
    }
    Optional<List<long[]>> found = forbiddenPrimeCubes(allowed, nFree, BOOLEAN_LIMIT);
    if (found.isEmpty()) {
      return false;
    }
    List<long[]> primes = found.get();
    int[] ids = new int[nFree];
    for (int j = 0; j < nFree; j++) {
      ids[j] = trail.id(t.column(freeColumns[j]));
    }
    List<int[]> cs = new ArrayList<>(primes.size());
    for (long[] prime : primes) {
      int mask = (int) prime[0];
      int val = (int) prime[1];
      int[] cl = new int[Integer.bitCount(mask)];
      int n = 0;
      for (int j = 0; j < nFree; j++) {
        if ((mask >> j & 1) != 0) {
          // the cube fixes column j to a value: the clause asks for the column to differ
          cl[n++] = -valueLit(ids[j], (val >> j & 1) == 0 ? lo[j] : hi[j]);
        }
      }
      cs.add(cl);
    }
    return addTableClauses(t, cs, auxiliaryVariables);
  }

  /** Marks every point that agrees with the accepted values of a tuple's columns from j on. */
  private static void markPoints(
      boolean[] allowed, boolean[] accepts0, boolean[] accepts1, int j, int point) {
    if (j == accepts0.length) {
      allowed[point] = true;
      return;
    }
    if (accepts0[j]) {
      markPoints(allowed, accepts0, accepts1, j + 1, point);
    }
    if (accepts1[j]) {
      markPoints(allowed, accepts0, accepts1, j + 1, point | 1 << j);
    }
  }

  /**
   * The prime cubes of the points of {0,1}^n that are not allowed, by Quine-McCluskey: each cube is
   * {mask of its fixed coordinates, their values}. Null when there are more than limit.
   *
   * @param allowed whether each point is allowed
   * @param n the dimension
   * @param limit the most prime cubes
   * @return the prime cubes (an empty list when every point is allowed), or empty when there are
   *     more than limit
   */
  static Optional<List<long[]>> forbiddenPrimeCubes(boolean[] allowed, int n, int limit) {
    // the merging below costs seconds on a random table of 12 columns, most often to find more
    // than limit prime cubes (bt_12: 60 such tables); counting them first over an array is fast
    if (n <= PRIME_COUNT_ARITY && forbiddenPrimeCount(allowed, n, limit) > limit) {
      return Optional.empty();
    }
    int full = (1 << n) - 1;
    Set<Long> level = new HashSet<>();
    for (int p = 0; p < allowed.length; p++) {
      if (!allowed[p]) {
        level.add((long) full << 32 | p);
      }
    }
    List<long[]> primes = new ArrayList<>();
    while (!level.isEmpty()) {
      Set<Long> next = new HashSet<>();
      Set<Long> merged = new HashSet<>();
      for (long c : level) {
        int mask = (int) (c >>> 32);
        int val = (int) c;
        for (int b = 0; b < n; b++) {
          int bit = 1 << b;
          if ((mask & bit) != 0 && (val & bit) == 0) {
            long other = (long) mask << 32 | (val | bit);
            if (level.contains(other)) {
              merged.add(c);
              merged.add(other);
              next.add((long) (mask & ~bit) << 32 | val);
            }
          }
        }
      }
      for (long c : level) {
        if (!merged.contains(c)) {
          if (primes.size() == limit) {
            return Optional.empty();
          }
          primes.add(new long[] {c >>> 32, (int) c});
        }
      }
      level = next;
    }
    return Optional.of(primes);
  }

  /** The most columns whose prime cubes {@link #forbiddenPrimeCount} counts (3^13 cubes). */
  private static final int PRIME_COUNT_ARITY = 13;

  /**
   * The number of prime cubes of the points of {0,1}^n that are not allowed, or a number above
   * limit once there are more. A cube is a base-3 number whose digit b is 0 or 1 for a coordinate
   * fixed to that value and 2 for a free one; it is an implicant when its point is not allowed, or
   * when both cubes with its lowest free coordinate fixed are, and prime when no fixed coordinate
   * can be freed.
   */
  static int forbiddenPrimeCount(boolean[] allowed, int n, int limit) {
    int[] pow = new int[n + 1];
    pow[0] = 1;
    for (int b = 0; b < n; b++) {
      pow[b + 1] = pow[b] * 3;
    }
    boolean[] implicant = new boolean[pow[n]];
    for (int c = 0; c < pow[n]; c++) {
      int x = c;
      int free = -1;
      int point = 0;
      for (int b = 0; b < n; b++, x /= 3) {
        int d = x % 3;
        if (d == 2) {
          if (free < 0) {
            free = b;
          }
        } else if (d == 1) {
          point |= 1 << b;
        }
      }
      implicant[c] =
          free < 0 ? !allowed[point] : implicant[c - 2 * pow[free]] && implicant[c - pow[free]];
    }
    int count = 0;
    for (int c = 0; c < pow[n]; c++) {
      if (!implicant[c]) {
        continue;
      }
      boolean prime = true;
      int x = c;
      for (int b = 0; b < n && prime; b++, x /= 3) {
        int d = x % 3;
        prime = d == 2 || !implicant[c + (2 - d) * pow[b]];
      }
      if (prime && ++count > limit) {
        return count;
      }
    }
    return count;
  }

  /** Whether every variable of the model has at most two values, so that it is a 0/1 CNF. */
  private boolean allBinary() {
    for (IntVar x : vars) {
      if (x != null && x.getSize() > 2) {
        return false;
      }
    }
    return true;
  }

  /**
   * Whether a free search whose model is clauses only, with no constraint left in the store once
   * {@link #encodeGraphs} has run, leaves all decisions to the SAT solver (as {@link
   * Branching#LITERALS}). On by default; the system property {@code jacop.lcg.pureClauseLiterals}
   * set to false turns it off.
   */
  static final boolean PURE_CLAUSE_LITERALS =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.pureClauseLiterals", "true"));

  /** Whether the model became clauses only and its search was left to the SAT solver. */
  public boolean pureClauses;

  /**
   * Turns the explanation checker on or off: every explanation is then derived again in a scratch
   * store, and so is the clause of every reason and conflict handed to the solver, after the
   * entries became literals, against the constraints whose explanations it combines; a wrong one
   * stops the solver with an {@link IllegalStateException}. The system property {@code
   * jacop.lcg.check=true} turns it on for every solver.
   *
   * @param on true to check explanations
   */
  public void setChecking(boolean on) {
    checker = on ? new ExplanationChecker(trail) : null;
  }

  /**
   * Returns the explanation checker, for its statistics.
   *
   * @return the checker, or null when checking is off
   */
  public ExplanationChecker checker() {
    return checker;
  }

  /**
   * Sets an action run at every solution while the store's domains are fixed to it, for example to
   * print the solution.
   *
   * @param action the action, or null for none
   */
  public void onSolution(Runnable action) {
    onSolution = action;
  }

  /**
   * Sets an action run after each solution of an enumeration ({@link #setEnumeration}) is printed
   * and blocked, while the store's domains are still fixed to it; it may stop the search.
   *
   * @param action the action, or null for none
   */
  public void onBlocked(Runnable action) {
    onBlocked = action;
  }

  /**
   * Makes {@link #solve} enumerate the solutions that differ on the given variables, as the search
   * for all solutions of a satisfaction model does: after each solution, given to the action of
   * {@link #onSolution}, the solver adds the clause that one of the variables takes another value
   * and goes on, with its learnt clauses, until it finds no more ({@link CdclSolver#UNSAT}: every
   * solution was found) or is stopped. Two solutions that differ only on other variables count as
   * one, so the variables are those whose values the solution callback prints (the output
   * variables). This is the solution blocking of Chuffed's all-solution search (Chu, Stuckey; "Lazy
   * clause generation reengineered", CP 2009). Call it before {@link #solve}, at the root.
   *
   * @param vars the variables that tell two solutions apart; variables fixed at the root are left
   *     out
   * @return false when one of the variables is not fixed and not a variable of the solver (it
   *     cannot be told apart), true when the enumeration is set
   */
  public boolean setEnumeration(Collection<? extends IntVar> vars) {
    if (objective >= 0 || proof != null) {
      throw new IllegalStateException("enumeration is for a satisfaction search without a proof");
    }
    int[] ids = new int[vars.size()];
    int n = 0;
    Set<Integer> seen = new HashSet<>();
    for (IntVar x : vars) {
      if (x.singleton()) {
        continue;
      }
      int i = idOf(x);
      if (i < 0 || unused[i]) {
        return false;
      }
      if (seen.add(i)) {
        ids[n++] = i;
      }
    }
    enumerated = Arrays.copyOf(ids, n);
    return true;
  }

  /** Statistics: the solutions that the enumeration excluded by a clause (see setEnumeration). */
  public long blockedSolutions;

  // the solutions excluded by the negation of their decisions, all on enumerated variables
  public long decisionBlocked;

  // whether an index is one of the enumerated variables
  private boolean[] isEnumerated;

  /**
   * The clause that excludes the last solution on the enumerated variables. When every decision of
   * the solver is an atom of an enumerated variable, the decisions imply the whole solution, and
   * every solution with the same values of the enumerated variables satisfies them: the negation of
   * the decisions is then the clause, as in Chuffed. It is shorter than one literal per enumerated
   * variable and watched on the latest decisions, where the clauses over all the enumerated
   * variables pile up on the watches of the same few literals: balanced brackets (52 printed
   * variables, 742,900 solutions) printed 4 times fewer solutions a second with them alone.
   */
  private int[] blockingClause() {
    if (isEnumerated == null) {
      isEnumerated = new boolean[vars.length];
      for (int i : enumerated) {
        isEnumerated[i] = true;
      }
    }
    int[] decisions = sat.decisionLiterals();
    boolean onEnumerated = true;
    for (int k = 0; k < decisions.length && onEnumerated; k++) {
      Atom a = atom(decisions[k]);
      onEnumerated = a != null && a.var < isEnumerated.length && isEnumerated[a.var];
    }
    if (onEnumerated) {
      decisionBlocked++;
      return negatedDecisions(decisions);
    }
    int[] clause = new int[enumerated.length];
    int n = 0;
    for (int i : enumerated) {
      IntDomain d = root[i];
      int v = solution[i];
      if (d.singleton()) {
        continue;
      }
      // x != v as a bound literal at the ends of the root domain, which [x = v] need not exist for
      if (v == d.min()) {
        clause[n++] = geLit(i, v + 1);
      } else if (v == d.max()) {
        clause[n++] = -geLit(i, v);
      } else {
        clause[n++] = -eqVar(i, v);
      }
    }
    return Arrays.copyOf(clause, n);
  }

  // the negation of the decisions, whose transient [x = v] (see assignLit) the clause links
  private int[] negatedDecisions(int[] decisions) {
    int[] clause = new int[decisions.length];
    for (int k = 0; k < decisions.length; k++) {
      clause[k] = -decisions[k];
      linkDecision(decisions[k]);
    }
    return clause;
  }

  // links a transient decision [x = v] (see assignLit) that a clause of this solver cites
  private void linkDecision(int lit) {
    int d = Math.abs(lit);
    if (transientLit[d] && litKind[d] == EQ_KIND) {
      linkEq(litVar[d], litValue[d], d);
    }
  }

  /**
   * Sets the action that takes the bound of the objective that {@link #minimize} has proved: no
   * solution better than the best one has a smaller value of the objective. It is called whenever
   * the search leaves the root with a better bound than before, after the root's propagation, so a
   * search without restarts reports the bounds that backjumps to the root prove. It may call {@link
   * #stop}.
   *
   * @param action the action, given the objective's smallest value at the root
   */
  public void onBound(LongConsumer action) {
    onBound = action;
  }

  /**
   * Gives a bound of the objective proved at the root, under the bound of branch and bound, to the
   * action of {@link #onBound} when it is larger than the last one given: by a restart, a
   * lower-bound run or a core of the core-guided phase.
   */
  void reportBound(long lower) {
    if (onBound != null && objective >= 0 && lower > lastBound) {
      lastBound = lower;
      onBound.accept(lower);
    }
  }

  /**
   * Returns the value of a variable in the last solution.
   *
   * @param x a variable of the store
   * @return its value
   */
  public int value(IntVar x) {
    if (solution == null) {
      throw new IllegalStateException("no solution");
    }
    return solution[trail.id(x)];
  }

  // ------------------------------------------------------------------ the external propagator

  @Override
  public void notifyLearntLiteral(int lit) {
    int dimacsVar = Math.abs(lit);
    if (litVar[dimacsVar] < 0) {
      return; // not an atom
    }
    if (branching != Branching.LITERALS) {
      bump(litVar[dimacsVar]);
    }
    if (dimacsVar < atomUse.length && atomUse[dimacsVar] == 1) {
      atomUse[dimacsVar] = 2;
      atomLiteralsLearnt++;
    }
    keep(lit);
  }

  @Override
  public void notifyAnalysedLiteral(int var) {
    if (var < litVar.length && litVar[var] >= 0 && branching != Branching.LITERALS) {
      int i = litVar[var];
      if (bumpedAt[i] != sat.conflicts) {
        bump(i); // each integer variable once per conflict, learnt ones not again
      }
    }
  }

  @Override
  public void notifyKeptLiteral(int lit) {
    keep(lit);
  }

  @Override
  public void notifyAssignment(int lit, boolean fixed) {
    if (numPending == pending.length) {
      pending = Arrays.copyOf(pending, 2 * numPending);
    }
    pending[numPending++] = lit;
  }

  @Override
  public void notifyNewDecisionLevel() {
    completed = false; // the solver did not take the model completedByAnnotation offered
    if (onBound != null && objective >= 0 && store.level == baseLevel) {
      rootBound();
    }
    store.setLevel(store.level + 1);
  }

  /**
   * Passes on the objective's bound at the root, at a fixpoint, when it is better than the last one
   * passed: the root holds the bound of branch and bound, so the objective's minimum there holds
   * for every solution better than the best one, and so does the bound of the core-guided phase.
   */
  private void rootBound() {
    long lower = vars[objective].min();
    if (coreSearch != null) {
      lower = Math.max(lower, coreSearch.lowerBound);
    }
    reportBound(lower);
  }

  // the values of the fixed variables when the SAT trail before the last decision is the longest
  // since the last restart
  private void saveTarget() {
    int level = sat.decisionLevel();
    if (level == 0) {
      return;
    }
    int assigned = sat.trailSize();
    if (assigned <= targetTrail) {
      return;
    }
    targetTrail = assigned;
    if (targetValue == null) {
      targetValue = new int[vars.length];
      targetSet = new boolean[vars.length];
    }
    targetSnapshots++;
    for (int i = 0; i < targetValue.length; i++) {
      IntVar x = vars[i];
      if (x != null && x.singleton()) {
        targetValue[i] = x.value();
        targetSet[i] = true;
      }
    }
    if (TARGET_BEST > 0 && assigned > bestTrail) {
      bestTrail = assigned;
      if (bestValue == null) {
        bestValue = new int[vars.length];
        bestSet = new boolean[vars.length];
      }
      for (int i = 0; i < bestValue.length; i++) {
        IntVar x = vars[i];
        bestSet[i] = x != null && x.singleton();
        if (bestSet[i]) {
          bestValue[i] = x.value();
        }
      }
    }
  }

  // every this many restarts the target becomes the values of the longest trail seen so far, as in
  // the best rephasing of CaDiCaL (Biere, CaDiCaL entering the SAT Race 2019; Biere and Fleury,
  // Chasing
  // Target Phases, POS 2020); 0 never; -Djacop.lcg.targetBest
  static final int TARGET_BEST = Integer.getInteger("jacop.lcg.targetBest", 1);

  private int[] bestValue;
  private boolean[] bestSet;
  private int bestTrail;
  private int targetRestarts;

  @Override
  public void notifyBacktrack(int level) {
    if (sat.conflicts != backtrackConflicts) {
      // a conflict led here: its last decision was on decisionVar
      backtrackConflicts = sat.conflicts;
      conflictVar = decisionVar;
      if (phase == null
          && activityBranching
          && (TARGET_PHASE == null ? freeSearch : Boolean.parseBoolean(TARGET_PHASE))) {
        saveTarget();
      }
    }
    heldFailure = null;
    trail.beginBacktrack();
    try {
      while (store.level > baseLevel + level) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    } finally {
      trail.endBacktrack();
    }
    // a variable fixed at the decision level it was taken off at, or below, may be free again
    while (numPopped > 0 && poppedLevel[numPopped - 1] > level) {
      int v = popped[--numPopped];
      heapOf(v).insert(v);
    }
    while (numAnnotationIndices > 0 && annotationLevel[numAnnotationIndices - 1] > level) {
      numAnnotationIndices--;
    }
    while (numLastLevels > 0 && lastLevel[numLastLevels - 1] > level) {
      lastSize = lastLevelSize[--numLastLevels];
    }
    // a notified literal at or below the level stays assigned, and the solver does not notify it
    // again: it is applied at the next propagation (the root's, when a probe stopped at the
    // deadline)
    int kept = 0;
    for (int k = 0; k < numPending; k++) {
      int lit = pending[k];
      if (sat.value(lit) != 0 && sat.levelOf(lit) <= level) {
        pending[kept++] = lit;
      }
    }
    numPending = kept;
    failed = false;
    completed = false;
    if (completionTested > level) {
      completionTested = -1;
      completionBlocker = -1;
    }
    pushed = Math.min(pushed, trail.size());
    numImplied = 0;
    release(level);
    if (linear != null) {
      imposeLearntLinear(level);
    }
  }

  private void learnLinear(LinearForm f) {
    // a learnt sum is a cutting-plane derivation, which a proof of rup steps cannot state
    if (f == null
        || !"learn".equals(linearMode)
        || proof != null
        || learntSeen.size() >= linearLimit) {
      return;
    }
    // the sum of the terms' largest magnitudes must fit in a long, with room
    double largest = Math.abs((double) f.c());
    for (int k = 0; k < f.vars().length; k++) {
      IntDomain d = root[trail.id(f.vars()[k])];
      largest += Math.abs((double) f.weights()[k]) * Math.max(Math.abs(d.min()), Math.abs(d.max()));
    }
    if (largest > 0x1p61 || !learntSeen.add(f)) {
      return;
    }
    learntLinear.add(f);
  }

  // per solver literal (at 2 * var, + 1 when negative): the linear constraint that last explained
  // it, whose explanation the solver may keep as a clause
  private Constraint[] keptOrigin = new Constraint[0];

  private void noteOrigin(int lit, Constraint c) {
    int key = 2 * Math.abs(lit) + (lit < 0 ? 1 : 0);
    if (key >= keptOrigin.length) {
      keptOrigin = Arrays.copyOf(keptOrigin, Math.max(key + 1, 2 * keptOrigin.length));
    }
    keptOrigin[key] = c;
  }

  private Constraint linearOrigin(int entry) {
    int lit = entry < cause.length ? cause[entry] : 0;
    if (lit == 0) {
      return null;
    }
    int key = 2 * Math.abs(lit) + (lit < 0 ? 1 : 0);
    return key < keptOrigin.length ? keptOrigin[key] : null;
  }

  /** The learnt linear sums so far, imposed or not, for tests. */
  Set<LinearForm> learntLinear() {
    return learntSeen;
  }

  // the learnt sums imposed, with the decision level of each, in order of levels: a constraint
  // imposed above the root leaves its variables when the store backtracks below that level
  private final List<LinearForm> liveLinear = new ArrayList<>();
  private int[] liveLevel = new int[16];

  // after backtracking to a level: the learnt sums imposed above it, and the new ones, are imposed
  // at it; at the root they stay for good. They hold in every solution of the model
  private void imposeLearntLinear(int level) {
    while (!liveLinear.isEmpty() && liveLevel[liveLinear.size() - 1] > level) {
      learntLinear.add(liveLinear.remove(liveLinear.size() - 1));
    }
    for (LinearForm f : learntLinear) {
      store.impose(new LearntLinear(f));
      if (liveLinear.size() == liveLevel.length) {
        liveLevel = Arrays.copyOf(liveLevel, 2 * liveLevel.length);
      }
      liveLevel[liveLinear.size()] = level;
      liveLinear.add(f);
      linearImposed++;
    }
    learntLinear.clear();
  }

  /**
   * Returns the counts of the cut-based conflict analysis (system property {@code
   * jacop.lcg.linear}), by outcome; empty when it is off.
   *
   * @return the counts
   */
  public Map<String, Long> linearStatistics() {
    if (linear == null) {
      return Map.of();
    }
    Map<String, Long> m = new TreeMap<>(linear.outcomes);
    m.put("learntTerms", linear.learntTerms);
    m.put("learntSteps", linear.learntSteps);
    m.put("imposed", linearImposed);
    return m;
  }

  // re-presolve at restarts, see setRestartPresolve
  private double restartPresolve;
  private int restartPresolveVariables = -1;
  private int rootAtPresolve;

  /** The restarts at which the root was presolved again. */
  public long represolves;

  /** The constraints that presolving at restarts found satisfied at the root and left out. */
  public long represolveEntailed;

  /**
   * Presolves the root again at a restart once the root literals learnt since the last time number
   * at least a share of the integer variables, as SCIP restarts its root when presolving/restartfac
   * (2.5%) of the variables got fixed. The re-presolve leaves out the constraints the root domains
   * satisfy: they can no longer prune in any branch, but they were still woken and propagated. Off
   * (0) by default.
   *
   * @param factor the share of the integer variables, 0 for no re-presolve.
   */
  public void setRestartPresolve(double factor) {
    this.restartPresolve = factor;
  }

  private void presolveAtRestart() {
    if (restartPresolveVariables < 0) {
      restartPresolveVariables = 0;
      for (int i = 0; i < store.size(); i++) {
        if (store.vars[i] instanceof IntVar) {
          restartPresolveVariables++;
        }
      }
    }
    int localRoot = sat.rootAssignments();
    if (localRoot - rootAtPresolve < restartPresolve * Math.max(1, restartPresolveVariables)) {
      return;
    }
    rootAtPresolve = localRoot;
    represolves++;
    Set<Constraint> constraints = Collections.newSetFromMap(new IdentityHashMap<>());
    for (int i = 0; i < store.size(); i++) {
      constraints.addAll(store.vars[i].dom().constraints());
    }
    for (Constraint c : constraints) {
      // at the root level of the search, which it does not backtrack below
      if (!c.isEntailed() && c instanceof SatisfiedPresent p && p.satisfied()) {
        store.markEntailed(c);
        represolveEntailed++;
      }
    }
  }

  // run once at the first restart to the root, see atRootAfter
  private Runnable rootAction;
  private long rootActionDelay;
  // the time from which the action may run
  private long rootActionAt;

  /**
   * Restarts the search to the root once the given time has passed, also under fixed search without
   * restarts, and runs the given action there, before the search goes on: for example to turn on a
   * propagator whose first, expensive, call is worth it only when the search does not end quickly.
   * Set it before solving.
   *
   * @param nanos the time from now, in nanoseconds.
   * @param action the action run at the root.
   */
  public void atRootAfter(long nanos, Runnable action) {
    rootActionDelay = nanos;
    rootActionAt = sat.now() + nanos;
    rootAction = () -> runRootActionInTime(action);
    sat.restartAt(rootActionAt);
  }

  // an earlier restart to the root (free search restarts often) leaves the action pending
  private void runRootActionInTime(Runnable action) {
    if (sat.now() < rootActionAt) {
      rootAction = () -> runRootActionInTime(action);
    } else {
      action.run();
    }
  }

  /**
   * Tells whether the action of {@link #atRootAfter} is still to run.
   *
   * @return true until it ran.
   */
  public boolean rootActionPending() {
    return rootAction != null;
  }

  @Override
  public void notifyRestart() {
    if (rootAction != null) {
      if (store.level == baseLevel) {
        Runnable action = rootAction;
        rootAction = null;
        action.run();
      } else {
        // under assumptions: at a later restart to the root
        sat.restartAt(sat.now() + rootActionDelay);
      }
    }
    // a restart under assumptions keeps their level, whose bounds hold only under them
    if (store.level == baseLevel) {
      deleteLpSteps();
      if (onBound != null && objective >= 0) {
        rootBound();
      }
      if (restartPresolve > 0) {
        presolveAtRestart();
      }
      if (!lazyCounters.isEmpty()) {
        decomposeActiveCounters();
      }
      exchangeShared();
    }
    targetTrail = 0;
    if (TARGET_BEST > 0 && bestValue != null && ++targetRestarts % TARGET_BEST == 0) {
      System.arraycopy(bestValue, 0, targetValue, 0, bestValue.length);
      System.arraycopy(bestSet, 0, targetSet, 0, bestSet.length);
    }
    boolean improved = improvedInRun;
    improvedInRun = false;
    if (keepImprovingRun && improved) {
      return; // the run that improved the best solution goes on in the same way
    }
    if (annotationDrop > 0
        && !annotationDropped
        && best == null
        && freeSearch
        && annotation != null
        && branching == Branching.ALTERNATE
        && sat.conflicts >= annotationDrop) {
      annotationDropped = true;
    }
    if (annotationDropped) {
      // the literals and the activity in turn
      annotationRun = false;
      activityBranching = !activityBranching;
    } else if (branching == Branching.ALTERNATE && annotation != null && freeSearch) {
      // the annotation, the literals and the activity in turn, with the activity completing the
      // annotation's runs
      runs++;
      int turn = 2 + (best == null ? literalRuns : literalRunsSolved);
      long r = runs % turn;
      annotationRun = r == 0;
      activityBranching = r == 0 || r == turn - 1;
    } else if (branching == Branching.ALTERNATE) {
      activityBranching = !activityBranching;
    } else if (annotation != null && freeSearch) {
      annotationRun = !annotationRun;
    } else if (annotation != null && fixedRestarts == FixedRestarts.ALTERNATE) {
      annotationRun = !annotationRun;
    } else if (annotation != null && fixedRestarts == FixedRestarts.TURNS) {
      runs++;
      annotationRun = runs % 3 == 0;
      activityBranching = runs % 3 != 1;
    }
    applyAnnotationChrono();
    if (booleansFirstTurns && activityBranching) {
      setBooleansFirst(!split);
    } else if (booleansFirstTurnsUntilSolution) {
      if (best == null && activityBranching && sat.conflicts >= booleansFirstTurnsAfter) {
        setBooleansFirst(!split);
        booleansFirstTurnsBeforeSolution++;
      } else if (best != null) {
        setBooleansFirst(splitAtStart);
      }
    }
  }

  /**
   * How learnt clauses are shrunk to one literal per lower decision level (all-UIP shrinking,
   * Fleury and Biere 2021) under lazy clause generation ({@code jacop.lcg.shrink}): {@code true}
   * replaces the literals of a level by any UIP of that level, {@code propagated} only by a UIP
   * that propagation set, not by the decision, and {@code false} keeps them all. Unset, fixed
   * search keeps them all and every other search shrinks to propagated UIPs. Under lazy clause
   * generation the literals of a lower level are bounds and values reached by propagation, which
   * other orders of the decisions reach too, while the decision pins the clause to one prefix of
   * the search: open stacks problem_20_20_1 under fixed search needs 90,000 conflicts when
   * shrinking to decisions and 39,000 without. Under free search, shrinking to propagated UIPs
   * keeps the short clauses that shrinking gave without the decisions: black-hole 19 with -f needs
   * 1,800 conflicts against 13,000 without shrinking and 3,600 with decisions.
   */
  static final String SHRINK = System.getProperty("jacop.lcg.shrink", "");

  // the shrinking set by setShrink, or null for the default of the search
  private Boolean shrinkSet;

  private void applyShrink(boolean fixedSearch) {
    boolean on;
    boolean toDecisions;
    if (shrinkSet != null) {
      on = shrinkSet;
      toDecisions = true;
    } else {
      switch (SHRINK) {
        case "true" -> {
          on = true;
          toDecisions = true;
        }
        case FALSE -> {
          on = false;
          toDecisions = false;
        }
        case "propagated" -> {
          on = true;
          toDecisions = false;
        }
        default -> {
          on = !fixedSearch;
          toDecisions = false;
        }
      }
    }
    sat.setShrink(on);
    sat.setShrinkToDecisions(toDecisions);
  }

  /**
   * Turns all-UIP shrinking of learnt clauses to any UIP of a level on or off, in place of the
   * default of the search (see {@link #SHRINK}).
   *
   * @param on whether to shrink
   */
  public void setShrink(boolean on) {
    shrinkSet = on;
    applyShrink(false);
  }

  /**
   * Semantic minimisation (Feydy, Schutt and Stuckey 2013): a learnt literal whose set of values of
   * its variable is inside the set of another learnt literal on the same variable implies that
   * literal, so the clause holds without it; for example {@code [x <= 2]} next to {@code [x <= 4]},
   * or {@code [x = 3]} next to {@code [x != 5]}.
   */
  @Override
  public int minimizeLearnt(int[] clause, int size) {
    if (!semantic) {
      return size;
    }
    if (minimizeKeys.length < size) {
      minimizeKeys = new long[2 * size];
      minimizeRemoved = new boolean[2 * size];
    }
    for (int k = 0; k < size; k++) {
      minimizeKeys[k] = (long) litVar[Math.abs(clause[k])] << 32 | k;
      minimizeRemoved[k] = false;
    }
    Arrays.sort(minimizeKeys, 0, size);
    int removed = 0;
    for (int from = 0, to; from < size; from = to) {
      long aVar = minimizeKeys[from] >>> 32;
      to = from + 1;
      while (to < size && minimizeKeys[to] >>> 32 == aVar) {
        to++;
      }
      if (to - from > 16 && aVar <= Integer.MAX_VALUE) {
        removed += minimizeGroup(clause, from, to);
        continue;
      }
      for (int a = from; a < to; a++) {
        int i = (int) minimizeKeys[a];
        if (i == 0 || litVar[Math.abs(clause[i])] < 0) {
          continue; // the asserting literal stays, and so do literals that are not atoms
        }
        for (int b = from; b < to; b++) {
          int j = (int) minimizeKeys[b];
          if (j != i && !minimizeRemoved[j] && implies(clause[i], clause[j])) {
            minimizeRemoved[i] = true;
            removed++;
            break;
          }
        }
      }
    }
    if (removed == 0) {
      return size;
    }
    int kept = 0;
    for (int k = 0; k < size; k++) {
      if (!minimizeRemoved[k]) {
        clause[kept++] = clause[k];
      }
    }
    return kept;
  }

  /**
   * Semantic minimisation of the literals of one variable, keys {@code from} to {@code to}, in
   * linear time for long groups: of the {@code [x >= v]} literals only the weakest can stay, and so
   * of the {@code [x < v]} ones, while an {@code [x = v]} literal goes when it implies another
   * literal of the group. Returns the number of literals removed.
   */
  private int minimizeGroup(int[] clause, int from, int to) {
    int lo = -1; // the [x >= v] literal with the smallest v
    int hi = -1; // the [x < v] literal with the largest v
    int holeMin = Integer.MAX_VALUE;
    int holeMax = Integer.MIN_VALUE;
    int holes = 0;
    for (int a = from; a < to; a++) {
      int i = (int) minimizeKeys[a];
      int l = clause[i];
      int d = Math.abs(l);
      if (litKind[d] == GE_KIND) {
        if (l > 0 && (lo < 0 || litValue[d] < litValue[Math.abs(clause[lo])])) {
          lo = i;
        } else if (l < 0 && (hi < 0 || litValue[d] > litValue[Math.abs(clause[hi])])) {
          hi = i;
        }
      } else if (l < 0) {
        holes++;
        holeMin = Math.min(holeMin, litValue[d]);
        holeMax = Math.max(holeMax, litValue[d]);
      }
    }
    // the weakest bounds go when they imply a hole: [x >= v] that x != w for w < v
    if (lo > 0 && holeMin < litValue[Math.abs(clause[lo])]) {
      minimizeRemoved[lo] = true;
    }
    if (hi > 0 && holeMax >= litValue[Math.abs(clause[hi])]) {
      minimizeRemoved[hi] = true;
    }
    int removed = (lo > 0 && minimizeRemoved[lo] ? 1 : 0) + (hi > 0 && minimizeRemoved[hi] ? 1 : 0);
    for (int a = from; a < to; a++) {
      int i = (int) minimizeKeys[a];
      if (i == 0 || i == lo || i == hi) {
        continue;
      }
      int l = clause[i];
      int d = Math.abs(l);
      boolean drop;
      if (litKind[d] == GE_KIND) {
        // implies the weakest bound of its side, or the hole the weakest one implies
        drop = true;
      } else if (l > 0) {
        long v = litValue[d];
        // x = v implies the weakest bound of a side it is on, or a hole at another value
        drop =
            lo >= 0 && v >= litValue[Math.abs(clause[lo])]
                || hi >= 0 && v < litValue[Math.abs(clause[hi])]
                || holes > 1
                || holes == 1 && holeMin != v;
      } else {
        drop = false; // x != v implies nothing else
      }
      if (drop) {
        minimizeRemoved[i] = true;
        removed++;
      }
    }
    return removed;
  }

  // whether literal a implies literal b, both on the same variable, by their sets of values
  private boolean implies(int a, int b) {
    int va = Math.abs(a);
    int vb = Math.abs(b);
    boolean aEq = litKind[va] == EQ_KIND;
    boolean bEq = litKind[vb] == EQ_KIND;
    if (aEq && a < 0) {
      return false; // x != v implies no other atom's literal on x
    }
    long aLo = a > 0 ? litValue[va] : Long.MIN_VALUE;
    long aHi = aEq || a < 0 ? litValue[va] - (aEq ? 0L : 1L) : Long.MAX_VALUE;
    if (bEq && b < 0) {
      return litValue[vb] < aLo || litValue[vb] > aHi;
    }
    long bLo = b > 0 ? litValue[vb] : Long.MIN_VALUE;
    long bHi = bEq || b < 0 ? litValue[vb] - (bEq ? 0L : 1L) : Long.MAX_VALUE;
    return bLo <= aLo && aHi <= bHi;
  }

  // bound literals linked per integer variable, see unkept
  private int[] linkedCount = new int[16];

  /**
   * Linked bound literals of one variable past which its new bound literals stay transient: short
   * reasons with one are not kept, and learnt clauses resolve one away. Each linked literal of a
   * variable is a step of the binary chain [x >= v] -> [x >= u] that every bound change of the
   * variable walks; on multi-agent-graph-coverage (arrival times 0..405) the kept 2-3 literal
   * reasons linked about 260 literals per variable and 81 % of all SAT assignments were chain
   * steps. CP-SAT keeps integer bounds out of its clauses altogether (its integer reasons are
   * expanded to Boolean ones in conflict analysis). {@link #setChainLimit} sets it (the FlatZinc
   * front end does so under free search with 64); {@code -Djacop.lcg.chainLimit} sets the limit in
   * every search. The default, 1024, only bounds a chain that grows with the search: a search that
   * refutes one interior value of a wide variable after another linked two bound literals per
   * conflict through its kept short reasons, and every decision then ran down the whole chain
   * (indomain_median on w = 5000 * a + b: 20,000 nodes in 2 s instead of more than 20 s).
   */
  private int chainLimit = Integer.getInteger("jacop.lcg.chainLimit", 1024);

  /**
   * Whether {@code -Djacop.lcg.chainLimit} is given, which then overrides {@link #setChainLimit}.
   */
  public static final boolean CHAIN_LIMIT_SET = System.getProperty("jacop.lcg.chainLimit") != null;

  /**
   * Sets the linked bound literals of one variable past which its new bound literals stay transient
   * (see {@link #unkept}); 1024 by default, {@code Integer.MAX_VALUE} turns it off.
   *
   * @param limit linked bound literals per variable
   */
  public void setChainLimit(int limit) {
    chainLimit = limit;
  }

  @Override
  public boolean unkept(int aVar) {
    if (aVar < decisionEq.length && decisionEq[aVar] && transientLit[aVar]) {
      // the short reasons of a decision [x = v] are the atoms of x it fixes: kept, they link it
      return true;
    }
    if (aVar >= transientLit.length || !transientLit[aVar] || litKind[aVar] != GE_KIND) {
      return false;
    }
    int i = litVar[aVar];
    return i < linkedCount.length && linkedCount[i] >= chainLimit;
  }

  @Override
  public int integerVariable(int aVar) {
    return semanticUip && aVar < litVar.length ? litVar[aVar] : -1;
  }

  /**
   * The atom equal to a conjunction of true atoms of one variable, when one exists: the values they
   * leave form one interval, after the {@code x != v} atoms at its ends, that touches a root bound
   * ({@code [x >= v]} or {@code [x <= v]}) or holds one value ({@code [x = v]}).
   */
  @Override
  public int semanticUip(int[] lits, int size) {
    int i = litVar[Math.abs(lits[0])];
    long lo = Long.MIN_VALUE;
    long hi = Long.MAX_VALUE;
    for (int k = 0; k < size; k++) {
      int d = Math.abs(lits[k]);
      long v = litValue[d];
      if (litKind[d] == GE_KIND) {
        if (lits[k] > 0) {
          lo = Math.max(lo, v);
        } else {
          hi = Math.min(hi, v - 1);
        }
      } else if (lits[k] > 0) {
        lo = Math.max(lo, v);
        hi = Math.min(hi, v);
      }
    }
    for (boolean moved = true; moved; ) {
      moved = false;
      for (int k = 0; k < size; k++) {
        int d = Math.abs(lits[k]);
        if (litKind[d] == EQ_KIND && lits[k] < 0 && (litValue[d] == lo || litValue[d] == hi)) {
          lo += litValue[d] == lo ? 1 : 0;
          hi -= litValue[d] == hi ? 1 : 0;
          moved = true;
        }
      }
    }
    for (int k = 0; k < size; k++) {
      int d = Math.abs(lits[k]);
      if (litKind[d] == EQ_KIND && lits[k] < 0 && lo < litValue[d] && litValue[d] < hi) {
        return 0; // a hole inside the interval
      }
    }
    int min = rootMin[i];
    int max = rootMax[i];
    if (lo > hi || lo <= min && hi >= max) {
      return 0;
    }
    int d = LiteralMap.NONE;
    if (lo == hi) {
      d = eq[i].get((int) lo);
    }
    if (d == LiteralMap.NONE && hi >= max) {
      return orZero(ge[i].get((int) lo), 1);
    }
    if (d == LiteralMap.NONE && lo <= min) {
      return orZero(ge[i].get((int) hi + 1), -1);
    }
    return orZero(d, 1);
  }

  private static int orZero(int d, int sign) {
    return d == LiteralMap.NONE ? 0 : sign * d;
  }

  private void setPropagated(int dimacsVar, int e) {
    if (dimacsVar >= propagated.length) {
      propagated = Arrays.copyOf(propagated, Math.max(dimacsVar + 1, 2 * propagated.length));
    }
    propagated[dimacsVar] = e;
  }

  /**
   * Makes {@link #minimize} look only for solutions better than the best one found outside this
   * solver, for example by another search of the same model in a parallel portfolio. The supplier
   * is read from the solver's thread whenever it takes clauses, and gives {@link Integer#MAX_VALUE}
   * as long as there is no such solution. When {@link #minimize} then ends without a better
   * solution, the best solution found outside is optimal.
   *
   * @param bound the objective value of the best solution found elsewhere
   */
  public void setSharedBound(IntSupplier bound) {
    sharedBound = bound;
  }

  /**
   * Makes activity branching prefer the values of the best solution found outside this solver
   * whenever it takes up that solution's bound (see {@link #setSharedBound}) and the solution is
   * better than its own: the search goes on near that solution, as it does near its own best
   * (solution-guided search, Beck 2007; CP-SAT's workers take the best solution as their hint in
   * the same way). The values are only preferred; the bound clause excludes the solution itself.
   *
   * @param solution the best solution found elsewhere, with the bound's objective value
   */
  public void setSharedPhase(SharedSolution solution) {
    sharedPhase = solution;
  }

  /**
   * Gives a solution found before the search, for example by a heuristic, that {@link #minimize}
   * takes as its best one: it searches only for better solutions, prefers the values of this one,
   * and its neighbourhood search relaxes around it. The solution must have been reported already;
   * the solver does not report it again. With a proof log it only gives the values as a phase.
   *
   * @param xs variables of the store, the objective among them
   * @param values their values in the solution
   */
  public void setIncumbent(IntVar[] xs, int[] values) {
    if (proof != null) {
      // a proof logs every solution it relies on
      setPhase(xs, values);
      return;
    }
    int[] p = new int[vars.length];
    for (int i = 0; i < vars.length; i++) {
      p[i] = vars[i] == null ? 0 : vars[i].min();
    }
    for (int k = 0; k < xs.length; k++) {
      int i = index(xs[k]);
      if (i >= 0) {
        p[i] = values[k];
      }
    }
    incumbent = p;
    incumbentVars = xs.clone();
    incumbentValues = values.clone();
    phase = p;
  }

  // a solution found before the search, which minimize takes as its best one, or null
  private int[] incumbent;
  private IntVar[] incumbentVars;
  private int[] incumbentValues;

  /**
   * Makes the solution given by {@link #setIncumbent} the best one of {@link #minimize}, around
   * which neighbourhood search relaxes as around a solution of its own. Its bound clause comes from
   * {@link #boundIncumbent}.
   */
  private void takeIncumbent() {
    int[] s = incumbent;
    incumbent = null;
    if (s == null || objective < 0 || objective >= s.length || vars[objective] == null) {
      return;
    }
    int v = s[objective];
    if (v < rootMin[objective] || v > rootMax[objective]) {
      return;
    }
    best = s;
    phase = s;
    if (lns != null) {
      // the store does not hold the solution: the neighbourhoods take its values
      lns.solution(incumbentVars, incumbentValues);
    }
  }

  /** Adds the bound of the solution given by {@link #setIncumbent}, as {@link #checkModel} does. */
  private void boundIncumbent() {
    if (best == null || best[objective] <= rootMin[objective]) {
      return;
    }
    // the literal first, so that its linking clauses come before the bound
    int lit = geLit(objective, best[objective]);
    structural.add(new int[] {-lit}); // objective <= v - 1
  }

  /**
   * Gives values that activity branching prefers until the first solution of this solver, for
   * example those of a solution found by local search.
   *
   * @param xs variables of the store
   * @param values their values
   */
  public void setPhase(IntVar[] xs, int[] values) {
    int[] p = new int[vars.length];
    for (int i = 0; i < vars.length; i++) {
      p[i] = vars[i] == null ? 0 : vars[i].min();
    }
    for (int k = 0; k < xs.length; k++) {
      int i = index(xs[k]);
      if (i >= 0) {
        p[i] = values[k];
      }
    }
    phase = p;
  }

  /**
   * Hands the store back for search without learning: its changes are no longer recorded, and the
   * layered-graph constraints that went to the solver as clauses are in the store again. The solver
   * cannot solve again afterwards; its best solution stays readable.
   */
  public void release() {
    trail.detach();
    for (LayeredGraphConstraint g : encodedGraphs) {
      g.restoreConstraint(store);
    }
    encodedGraphs.clear();
    // search without learning needs the propagators of the constraints that became clauses
    for (Constraint c : encodedConstraints) {
      // removeConstraint only marked it as entailed above the root
      store.clearEntailed(c);
      c.impose(store);
    }
    encodedConstraints.clear();
  }

  /**
   * Lends the store to search without learning for a while, keeping the solver, its learnt clauses
   * and its trail: the trail stops recording, and the constraints that went to the solver as
   * clauses propagate again. The caller must open a store level above the root first, run its
   * search above it, remove it, and then call the returned action, which takes the constraints back
   * and records again; {@link #solve} then goes on where it stopped.
   *
   * @return the action that gives the store back to the solver
   */
  public Runnable lend() {
    trail.suspend();
    List<Constraint> lent = new ArrayList<>(encodedGraphs.size() + encodedConstraints.size());
    lent.addAll(encodedGraphs);
    lent.addAll(encodedConstraints);
    int[] entailedAt = new int[lent.size()];
    for (int k = 0; k < entailedAt.length; k++) {
      entailedAt[k] = lent.get(k).entailedAt();
    }
    for (LayeredGraphConstraint g : encodedGraphs) {
      g.restoreConstraint(store);
    }
    for (Constraint c : encodedConstraints) {
      // imposed above the root: removing that level detaches the constraint again
      store.clearEntailed(c);
      c.impose(store);
    }
    return () -> {
      for (int k = 0; k < entailedAt.length; k++) {
        lent.get(k).setEntailedAt(entailedAt[k]);
      }
      trail.resume();
    };
  }

  /**
   * Stops recording the store's changes, for a solver built on a store level of its own that the
   * caller removes next: the backtrack restores the constraints that went to the solver as clauses
   * (they are only marked as entailed above the root), which {@link #release} would impose a second
   * time. The solver cannot solve again afterwards; its best solution stays readable.
   */
  public void detach() {
    trail.detach();
    encodedGraphs.clear();
    encodedConstraints.clear();
  }

  /**
   * Tells whether the best solution has a value for x: there is one, and x existed when the solver
   * was built.
   *
   * @param x the variable
   * @return true when {@link #value} gives x's value
   */
  public boolean hasValue(IntVar x) {
    return solution != null && trail.id(x) < solution.length;
  }

  /**
   * Shares clauses with the solvers of the same model in other threads: learnt clauses of at most
   * the given size and LBD over atoms of named variables, and the root bounds of those variables,
   * go out at restarts, when those of the other solvers come in. The store holds the model all
   * solvers share plus the constraints named by {@code added} (such as symmetry breaking), and the
   * shared bound must be the cost of a solution all of them know of; see {@link SharedClauses}.
   *
   * @param pool the clauses of all solvers
   * @param added the constraints the store adds to the shared model, the same text for the same
   *     constraints in every solver; empty when it adds none
   * @param name the name of a variable in the model, or null for a variable of this store only
   * @param size the largest learnt clause shared
   * @param lbd the largest LBD of a learnt clause shared
   */
  public void setSharedClauses(
      SharedClauses pool, String added, Function<IntVar, String> name, int size, int lbd) {
    if (pool == null || sat.hasProof()) {
      return;
    }
    shared = pool;
    sharedSource = pool.newSource(added);
    sharedId = new int[vars.length];
    publishedMin = new int[vars.length];
    publishedMax = new int[vars.length];
    int top = -1;
    for (int i = 0; i < vars.length; i++) {
      sharedId[i] = -1;
      if (vars[i] != null && !root[i].singleton()) {
        String n = name.apply(vars[i]);
        if (n != null) {
          sharedId[i] = pool.id(n);
          top = Math.max(top, sharedId[i]);
          publishedMin[i] = rootMin[i];
          publishedMax[i] = rootMax[i];
        }
      }
    }
    sharedLocal = new int[top + 1];
    Arrays.fill(sharedLocal, -1);
    for (int i = 0; i < vars.length; i++) {
      if (sharedId[i] >= 0) {
        sharedLocal[sharedId[i]] = i;
      }
    }
    sat.setLearntExport(size, lbd);
  }

  /**
   * Divides the search with the other solvers of a shared tree instead of searching the whole tree:
   * {@link #solve} and {@link #minimize} (as plain branch and bound, without the core-guided phase,
   * lower-bound runs, bisection or neighbourhoods) solve the cubes this solver takes, and split its
   * cube when another solver waits. Needs {@link #setSharedClauses} first, for the names of the
   * variables; the tree refuses a solver whose added constraints differ from the others'.
   *
   * @param shared the tree
   * @param added the constraints the store adds to the shared model, as for {@link
   *     #setSharedClauses}
   * @return whether this solver takes part
   */
  public boolean setSharedTree(SharedTree shared, String added) {
    return setSharedTree(shared, added, null);
  }

  /**
   * Divides the search with the other solvers of a shared tree, as {@link
   * #setSharedTree(SharedTree, String)}, with cubes over the variables that {@code name} names,
   * which can be more than the variables whose clauses are shared. A solver splits only on a
   * decision on such a variable: when the model's decision variables have no name there (the
   * elements of an array of variables), the last cube stays with one solver while the others wait.
   *
   * @param shared the tree
   * @param added the constraints the store adds to the shared model, as for {@link
   *     #setSharedClauses}
   * @param name the name of a variable in the model, the same in every solver of the tree, or null
   *     for a variable of this store only; null for the names of {@link #setSharedClauses}
   * @return whether this solver takes part
   */
  public boolean setSharedTree(SharedTree shared, String added, Function<IntVar, String> name) {
    if (sharedId == null || proof != null || !shared.join(added)) {
      return false;
    }
    tree = shared;
    treeId = sharedId;
    treeLocal = sharedLocal;
    if (name != null) {
      treeId = new int[vars.length];
      int top = -1;
      for (int i = 0; i < vars.length; i++) {
        treeId[i] = sharedId[i];
        // a variable fixed at the root here is named too: another solver of the tree may not have
        // it fixed (a side component its time budget left open) and split on it
        if (treeId[i] < 0 && vars[i] != null) {
          String n = name.apply(vars[i]);
          if (n != null) {
            treeId[i] = this.shared.id(n);
          }
        }
        top = Math.max(top, treeId[i]);
      }
      treeLocal = new int[top + 1];
      Arrays.fill(treeLocal, -1);
      for (int i = 0; i < vars.length; i++) {
        if (treeId[i] >= 0) {
          treeLocal[treeId[i]] = i;
        }
      }
    }
    return true;
  }

  /**
   * Solves the cubes of the shared tree until the tree is complete: UNSAT when every cube is closed
   * (no solution, or none better than the best one, own or shared), SAT for a solution of a
   * satisfaction problem, UNKNOWN on a stop or the time-out.
   */
  private int solveInTree() {
    while (true) {
      int[] taken = tree.take(() -> stopRequested || sat.now() > sat.deadline());
      if (taken == null) {
        return tree.isComplete() ? CdclSolver.UNSAT : CdclSolver.UNKNOWN;
      }
      treeCubes++;
      cube = taken;
      boolean open = true;
      try {
        int result = solveCube();
        if (result == CdclSolver.UNSAT) {
          tree.closed(cube);
          treeClosed++;
          open = false;
        } else if (result == CdclSolver.SAT) {
          tree.closed(cube);
          open = false;
          tree.complete();
          return result;
        } else if (result == UNSAT_ALL) {
          tree.closed(cube);
          open = false;
          tree.complete();
          return CdclSolver.UNSAT;
        } else {
          return result;
        }
      } finally {
        if (open) {
          tree.release(cube);
        }
        cube = null;
      }
    }
  }

  // the result of solveCube when the whole tree has no solution, not only the cube
  private static final int UNSAT_ALL = -100;

  /** Solves under {@link #cube}, extending it after each split, until it is closed or stopped. */
  private int solveCube() {
    while (true) {
      int[] assumed = cubeLiterals(cube);
      if (assumed == null) {
        return CdclSolver.UNSAT; // an atom of the cube is false at the root
      }
      splitAtom = null;
      int result = solve(assumed);
      if (result == CdclSolver.UNSAT) {
        return !sat.isOk() || sat.failedAssumptions().length == 0 ? UNSAT_ALL : result;
      }
      if (result == CdclSolver.SAT) {
        return result;
      }
      if (sharedBoundUnreachable) {
        return UNSAT_ALL; // no solution beats the shared bound at all
      }
      if (splitAtom == null || stopRequested || sat.now() > sat.deadline()) {
        return result;
      }
      cube = SharedTree.extend(cube, splitAtom[0], splitAtom[1], splitAtom[2]);
    }
  }

  /** The cube's atoms as this solver's literals, or null when one of them is false at the root. */
  private int[] cubeLiterals(int[] c) {
    int[] lits = new int[c.length / 3];
    int size = 0;
    for (int k = 0; k < c.length; k += 3) {
      int id = c[k];
      int i = id < treeLocal.length ? treeLocal[id] : -1;
      boolean negated = c[k + 1] >= SharedClauses.NEGATED;
      int kind = c[k + 1] % SharedClauses.NEGATED;
      int v = c[k + 2];
      if (i < 0) {
        throw new IllegalStateException("a cube on a variable this solver does not have");
      }
      IntDomain r = root[i];
      boolean atRootTrue;
      boolean atRootFalse;
      if (kind == SharedClauses.GE) {
        atRootTrue = v <= r.min();
        atRootFalse = v > r.max();
      } else {
        atRootFalse = !r.contains(v);
        atRootTrue = r.singleton(v);
      }
      if (atRootTrue || atRootFalse) {
        if (atRootTrue == negated) {
          return null;
        }
        continue;
      }
      int d = kind == SharedClauses.GE ? geVar(i, v) : eqVar(i, v);
      lits[size++] = negated ? -d : d;
    }
    return Arrays.copyOf(lits, size);
  }

  @Override
  public void notifyTopDecision(int lit) {
    if (tree == null || cube == null || splitAtom != null || !tree.wantsSplit()) {
      return;
    }
    int d = Math.abs(lit);
    int i = d < litVar.length ? litVar[d] : -1;
    if (i < 0 || treeId[i] < 0) {
      // an auxiliary literal or a variable of this store only, such as the objective: no split on
      // it. With the fixpoint's atoms pushed before a conflict, the objective's atoms stay in the
      // conflict clauses, and every run of a 60-item knapsack under portfolio-split=4 decided on
      // the objective first, so the tree never split (30 s instead of 2 s); the split is then on
      // the next decision on a shared variable (30 of 30 runs in 1-2 s). Without the push the
      // split waits for the next run, as before: deferred, it timed out in 3 of 34 runs
      if (pushBeforeConflict) {
        sat.notifyNextDecision();
      }
      return;
    }
    int kind = litKind[d] + (lit < 0 ? SharedClauses.NEGATED : 0);
    int negatedKind = litKind[d] + (lit < 0 ? 0 : SharedClauses.NEGATED);
    tree.split(SharedTree.extend(cube, treeId[i], negatedKind, litValue[d]));
    treeSplits++;
    splitAtom = new int[] {treeId[i], kind, litValue[d]};
    sat.interrupt();
  }

  @Override
  public void notifyLearnt(int[] clause, int lbd) {
    if (miner != null) {
      mine(clause);
    }
    if (shared == null) {
      return;
    }
    int[] c = new int[2 + 3 * clause.length];
    c[0] = sharedSource;
    c[1] = lbd;
    for (int k = 0; k < clause.length; k++) {
      int d = Math.abs(clause[k]);
      int i = d < litVar.length ? litVar[d] : -1;
      if (i < 0 || sharedId[i] < 0) {
        return; // an auxiliary literal or a variable of this store only
      }
      c[2 + 3 * k] = sharedId[i];
      c[3 + 3 * k] = litKind[d] + (clause[k] < 0 ? SharedClauses.NEGATED : 0);
      c[4 + 3 * k] = litValue[d];
    }
    exportBatch.add(c);
    clausesExported++;
  }

  @Override
  public int[] importedClause() {
    return imports.poll();
  }

  /** At the root: gives out the new learnt clauses and root bounds, takes in the others'. */
  private void exchangeShared() {
    if (shared == null || failed) {
      return;
    }
    for (int i = 0; i < sharedId.length; i++) {
      if (sharedId[i] < 0) {
        continue;
      }
      IntVar x = vars[i];
      if (x.min() > publishedMin[i]) {
        publishedMin[i] = x.min();
        exportBatch.add(new int[] {sharedSource, 1, sharedId[i], SharedClauses.GE, x.min()});
        boundsExported++;
      }
      if (x.max() < publishedMax[i]) {
        publishedMax[i] = x.max();
        exportBatch.add(
            new int[] {
              sharedSource, 1, sharedId[i], SharedClauses.GE + SharedClauses.NEGATED, x.max() + 1
            });
        boundsExported++;
      }
    }
    if (!exportBatch.isEmpty()) {
      shared.publish(exportBatch);
      exportBatch.clear();
    }
    List<int[]> in = new ArrayList<>();
    sharedRead = shared.read(sharedRead, sharedSource, in);
    for (int[] c : in) {
      int[] clause = localClause(c);
      if (clause == null) {
        clausesSkipped++;
      } else {
        imports.add(clause);
        clausesImported++;
      }
    }
  }

  /**
   * A shared clause in this solver's literals, without the atoms false at the root; null when an
   * atom is true at the root, a variable is not in this store, or a literal of a clause of two or
   * more atoms does not exist here (new literals cost more than the clause saves).
   */
  private int[] localClause(int[] c) {
    int n = (c.length - 2) / 3;
    int[] clause = new int[n];
    int size = 0;
    for (int k = 0; k < n; k++) {
      int id = c[2 + 3 * k];
      int i = id < sharedLocal.length ? sharedLocal[id] : -1;
      if (i < 0) {
        return null;
      }
      boolean negated = c[3 + 3 * k] >= SharedClauses.NEGATED;
      int kind = c[3 + 3 * k] % SharedClauses.NEGATED;
      int v = c[4 + 3 * k];
      IntDomain r = root[i];
      boolean atRootTrue;
      boolean atRootFalse;
      if (kind == SharedClauses.GE) {
        atRootTrue = v <= r.min();
        atRootFalse = v > r.max();
      } else {
        atRootFalse = !r.contains(v);
        atRootTrue = r.singleton(v);
      }
      if (atRootTrue || atRootFalse) {
        if (atRootTrue != negated) {
          return null; // the clause holds at the root
        }
        continue;
      }
      int d = (kind == SharedClauses.GE ? ge : eq)[i].get(v);
      if (d == LiteralMap.NONE) {
        if (n > 1) {
          return null;
        }
        d = kind == SharedClauses.GE ? geVar(i, v) : eqVar(i, v);
      } else {
        keep(d);
      }
      clause[size++] = negated ? -d : d;
    }
    return Arrays.copyOf(clause, size);
  }

  /** Stops {@link #solve} and {@link #minimize}, also when called from another thread. */
  public void stop() {
    stopRequested = true;
    sat.cancel();
  }

  /**
   * Takes back {@link #stop()}, for a solver that searches again after a slice of another search: a
   * later {@link #solve} or {@link #minimize} runs with the learnt clauses kept.
   */
  public void unstop() {
    stopRequested = false;
    sat.uncancel();
  }

  @Override
  public int[] externalClause() {
    linkKept();
    if (!missingValueLiterals.isEmpty()) {
      for (long key : missingValueLiterals) {
        int i = (int) (key >>> 32);
        int v = (int) key;
        if (root[i].contains(v)) {
          eqVar(i, v);
        }
      }
      missingValueLiterals.clear();
    }
    if (structural.isEmpty()
        && sharedBound != null
        && proof == null
        && objective >= 0
        && !coreMode) {
      importBound();
    }
    return structural.poll();
  }

  /** Adds the clause that the objective is below a better bound found elsewhere. */
  private void importBound() {
    int localShared = sharedBound.getAsInt();
    if (localShared >= importedBound || (best != null && localShared >= best[objective])) {
      return;
    }
    importedBound = localShared;
    if (localShared <= rootMin[objective]) {
      sharedBoundUnreachable = true;
      sat.cancel();
    } else if (localShared <= rootMax[objective]) {
      // the literal first, so that its linking clauses come before the bound
      int lit = geLit(objective, localShared);
      structural.add(new int[] {-lit}); // objective <= shared - 1
      if (sharedPhase != null) {
        takeSharedPhase();
      }
    }
  }

  /** Prefers the values of the shared solution, keeping the preferred values of other variables. */
  private void takeSharedPhase() {
    int[] p = new int[vars.length];
    for (int i = 0; i < vars.length; i++) {
      if (phase != null && i < phase.length) {
        p[i] = phase[i];
      } else if (vars[i] != null) {
        p[i] = vars[i].min();
      }
    }
    boolean[] taken = {false};
    sharedPhase.values(
        (x, v) -> {
          int i = index(x);
          if (i >= 0 && i < p.length) {
            p[i] = v;
            taken[0] = true;
          }
        });
    if (taken[0]) {
      phase = p;
      sharedPhases++;
    }
  }

  /**
   * Pushes the atoms the store recorded to the solver one at a time, each with its explanation as
   * reason; once all are in, applies the solver's new assignments to the domains and propagates the
   * store. A failure is returned as a false literal whose reason is the conflict clause, which the
   * solver takes as a conflict.
   */
  // whether a constraint failure first pushes the atoms of its fixpoint (see setPushBeforeConflict)
  private boolean pushBeforeConflict =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.pushBeforeConflict", "true"));

  /**
   * Whether the system property jacop.lcg.pushBeforeConflict is set (tests leave it alone then).
   */
  public static final boolean PUSH_BEFORE_CONFLICT_SET =
      System.getProperty("jacop.lcg.pushBeforeConflict") != null;

  // the atoms of a failure held back while the atoms of its fixpoint are pushed, or null
  private EntryList heldFailure;
  private final EntryList heldAtoms = new EntryList();
  // the constraint whose failure heldFailure holds
  private Constraint heldFailedBy;

  /**
   * Sets whether a constraint failure first hands the solver the atoms its fixpoint recorded and
   * did not push yet, and only then the conflict, whose clause cites those atoms instead of their
   * explanations. Conflict analysis resolves them lazily and can stop at one of them, as in lazy
   * clause generation with literals created on demand (Feydy and Stuckey, Lazy Clause Generation
   * Reengineered, CP 2009). Expanded at once, the conflict clauses of a failure of Alldiff on
   * ghoulomb had 406 literals on average and those of XplusYeqZ 187. Off with proof logging. The
   * default is the system property jacop.lcg.pushBeforeConflict, true when unset.
   *
   * @param on whether to push the fixpoint's atoms before the conflict
   */
  public void setPushBeforeConflict(boolean on) {
    pushBeforeConflict = on;
  }

  /** Statistics: failures whose fixpoint atoms were pushed before the conflict. */
  public long heldFailures;

  @Override
  public int propagate() {
    propagationCut = false;
    if (failed) {
      return 0;
    }
    while (true) {
      while (numImplied > 0) {
        int lit = impliedLits[--numImplied];
        if (sat.value(lit) <= 0) {
          setPropagated(Math.abs(lit), impliedEntries[numImplied]);
          return lit;
        }
      }
      while (pushed < trail.size()) {
        int e = pushed;
        if (defer(e)) {
          deferredAtoms++;
          pushed++;
          continue;
        }
        int lit = atomLit(e);
        if (sat.value(lit) > 0) {
          // a transient literal implies no linked one by a clause: the nearest is pushed too
          int next = linkedNeighbour(e, lit);
          if (next != 0 && sat.value(next) <= 0) {
            setPropagated(Math.abs(next), e);
            return next;
          }
          pushed++;
          continue;
        }
        int dimacsVar = Math.abs(lit);
        setPropagated(dimacsVar, e);
        if (dimacsVar >= atomUse.length) {
          atomUse = Arrays.copyOf(atomUse, propagated.length);
        }
        if (atomUse[dimacsVar] == 0) {
          atomUse[dimacsVar] = 1;
          atomLiterals++;
        }
        atomsPropagated++;
        return lit;
      }
      if (heldFailure != null) {
        EntryList atoms = heldFailure;
        heldFailure = null;
        return conflict(atoms, 0, heldFailedBy);
      }
      if (numPending == 0 && !store.hasPendingConstraints()) {
        return 0;
      }
      int from = trail.size();
      for (int k = 0; k < numPending; k++) {
        int lit = pending[k];
        try {
          apply(lit);
        } catch (FailException _) {
          IntVar x = vars[litVar[Math.abs(lit)]];
          EntryList atoms = failureAtoms;
          atoms.clear();
          trail.atomsBefore(x, trail.size(), atoms);
          return conflict(atoms, lit, null);
        }
        if (trail.size() > cause.length) {
          cause = Arrays.copyOf(cause, Math.max(trail.size(), 2 * cause.length));
        }
        for (; from < trail.size(); from++) {
          cause[from] = lit;
        }
      }
      numPending = 0;
      int consistent = storeConsistency();
      if (consistent < 0) {
        // the propagation stopped at the deadline: no failure, and the solver stops with no answer
        propagationCut = true;
        return 0;
      }
      if (consistent == 0) {
        constraintConflicts++;
        EntryList atoms = failureAtoms;
        atoms.clear();
        if (linear != null) {
          learnLinear(linear.analyse(store.recentlyFailedConstraint, store.level));
        }
        boolean own = trail.explainFailure(store.recentlyFailedConstraint, atoms);
        if (PROOF_TRACE && proof != null) {
          proof.comment((own ? "failure " : "generic failure ") + store.recentlyFailedConstraint);
        }
        if (proof != null) {
          proofCardinality(store.recentlyFailedConstraint, atoms, 0, -1);
          proofCircuit(store.recentlyFailedConstraint, atoms, 0, -1);
          proofEnergy(store.recentlyFailedConstraint, atoms, 0, -1);
          proofLp(store.recentlyFailedConstraint, atoms, 0, -1);
          proofLinearBounds(store.recentlyFailedConstraint, atoms, 0, -1);
        }
        count(store.recentlyFailedConstraint, own, atoms.size(), 3);
        if (RucopTrace.EXPLANATIONS) {
          traceExplanation(store.recentlyFailedConstraint, own, -1, atoms, 0);
        }
        useCounter(store.recentlyFailedConstraint);
        measure(store.recentlyFailedConstraint, own, -1, atoms, 0);
        if (checker != null) {
          verify(checker.checkFailure(store.recentlyFailedConstraint, atoms));
        }
        if (pushBeforeConflict && pushed < trail.size() && proof == null) {
          heldFailures++;
          heldAtoms.clear();
          for (int k = 0; k < atoms.size(); k++) {
            heldAtoms.addFrom(atoms, k);
          }
          heldFailure = heldAtoms;
          heldFailedBy = store.recentlyFailedConstraint;
          numPending = 0;
          continue;
        }
        return conflict(atoms, 0, store.recentlyFailedConstraint);
      }
    }
  }

  // the consistency deadline of the store (System.currentTimeMillis()) for the deadline of the
  // solver it was computed from
  private long storeDeadline;
  private long storeDeadlineOf = Long.MAX_VALUE;

  // whether the last propagate() returned 0 at the deadline, inside the propagation of the store
  private boolean propagationCut;

  @Override
  public boolean propagationCut() {
    return propagationCut;
  }

  /**
   * Propagates the store, which stops at the deadline of the solver: bounds that creep one unit per
   * step between constraints (x &lt; y &lt; z &lt; x over wide domains) take one call minutes, and
   * the trail records every step. A propagation stopped there is no failure.
   *
   * @return 1 at the fixpoint, 0 on a failure, -1 when the deadline stopped the propagation
   */
  private int storeConsistency() {
    long deadline = sat.deadline();
    boolean own =
        deadline != Long.MAX_VALUE
            && !CdclSolver.VIRTUAL_CLOCK
            && store.getConsistencyDeadline() == 0;
    if (own) {
      if (deadline != storeDeadlineOf) {
        storeDeadlineOf = deadline;
        long left = Math.max(0, deadline - System.nanoTime());
        storeDeadline = System.currentTimeMillis() + (left + 999_999) / 1_000_000;
      }
      store.setConsistencyDeadline(storeDeadline);
    }
    try {
      if (store.consistency()) {
        return 1;
      }
      if (store.isConsistencyDeadlinePassed()) {
        // the queue of the store is kept: the next propagation goes on from there
        store.isLastConsistencyFailure = false;
        return -1;
      }
      return 0;
    } finally {
      if (own) {
        store.setConsistencyDeadline(0);
      }
    }
  }

  /**
   * Adds the reason entries of an entry to {@code out}; an entry recorded while applying a solver
   * literal is explained by its variable's atoms before it and that literal, which is returned.
   *
   * @return the solver literal that is part of the reason, or 0
   */
  // constraints that gave a deferred removal the generic reason: their removals are pushed again,
  // since a clause citing one cites every atom of their variables in its place
  private final Set<Constraint> genericDeferred =
      Collections.newSetFromMap(new IdentityHashMap<>());

  private int explainEntry(int e, EntryList out) {
    if (trail.reason(e) == null) {
      trail.atomsBefore(trail.variable(e), e, out);
      return cause[e];
    }
    int mark = out.size();
    boolean own = trail.explain(e, out);
    if (PROOF_TRACE && proof != null) {
      proof.comment((own ? "reason " : "generic reason ") + trail.reason(e));
    }
    if (proof != null) {
      proofCardinality(trail.reason(e), out, mark, e);
      proofCircuit(trail.reason(e), out, mark, e);
      proofEnergy(trail.reason(e), out, mark, e);
      proofLp(trail.reason(e), out, mark, e);
      proofLinearBounds(trail.reason(e), out, mark, e);
    }
    if (!own && e < pushed && trail.kind(e) == AtomicTrail.NE && !inSolver(e)) {
      genericDeferred.add(trail.reason(e));
    }
    count(trail.reason(e), own, out.size() - mark, 0);
    if (RucopTrace.EXPLANATIONS) {
      traceExplanation(trail.reason(e), own, e, out, mark);
    }
    useCounter(trail.reason(e));
    measure(trail.reason(e), own, e, out, mark);
    if (checker != null) {
      clauseSources.add(trail.reason(e));
      EntryList reason = new EntryList();
      for (int k = mark; k < out.size(); k++) {
        reason.addFrom(out, k);
      }
      verify(checker.checkReason(e, reason));
    }
    return 0;
  }

  // with the checker on: the constraints whose explanations the clause being built combines
  // in order of insertion
  private final Set<Constraint> clauseSources = new LinkedHashSet<>();

  /**
   * With the checker on, checks the clause handed to the solver, after every conversion of the
   * explanations' entries into literals, against the constraints whose explanations it combines.
   */
  private void checkClause(int[] clause, String what) {
    int n = clause.length;
    IntVar[] xs = new IntVar[n];
    int[] kinds = new int[n];
    int[] values = new int[n];
    for (int k = 0; k < n; k++) {
      int lit = clause[k];
      int d = Math.abs(lit);
      if (d >= litVar.length || litVar[d] < 0) {
        checker.clausesSkipped++;
        return;
      }
      xs[k] = vars[litVar[d]];
      int v = litValue[d];
      // the negation of the literal
      if (litKind[d] == GE_KIND) {
        kinds[k] = lit > 0 ? AtomicTrail.LE : AtomicTrail.GE;
        values[k] = lit > 0 ? v - 1 : v;
      } else {
        kinds[k] = lit > 0 ? AtomicTrail.NE : ExplanationChecker.EQ;
        values[k] = v;
      }
    }
    verify(checker.checkClause(clauseSources, xs, kinds, values, n, what));
  }

  // prints the entries of an explanation, with an excluded value or slack where one has it
  private static void traceExplanation(Constraint c, boolean own, int e, EntryList out, int mark) {
    StringBuilder b = new StringBuilder("%% EXPL ");
    b.append(c == null ? "none" : c.getClass().getSimpleName()).append(own ? " own " : " gen ");
    b.append(e).append(" :");
    for (int k = mark; k < out.size(); k++) {
      b.append(' ').append(out.get(k));
      if (out.hasExcludedValue(k)) {
        b.append('x').append(out.excludedValue(k));
      }
      if (out.slack(k) != 0) {
        b.append('s').append(out.slack(k));
      }
    }
    RucopTrace.line(b.toString());
  }

  // per constraint class: reasons, generic reasons and atoms in them, then the same for failures
  private void count(Constraint c, boolean own, int atoms, int at) {
    long[] counts =
        explanationCounts.computeIfAbsent(
            c == null ? "none" : c.getClass().getSimpleName(), k -> new long[8]);
    counts[at]++;
    if (!own) {
      counts[at + 1]++;
    } else if (trail.replayed()) {
      counts[6 + at / 3]++;
    }
    counts[at + 2] += atoms;
  }

  // every minimality-th explanation: how many of its atoms propagation needs (and how many of
  // those a weaker earlier atom replaces), per class and kind (own or generic, reason or failure)
  private void measure(Constraint c, boolean own, int entry, EntryList out, int mark) {
    if (minimiser == null || c == null || ++untilMinimised < minimality) {
      return;
    }
    untilMinimised = 0;
    EntryList reason = new EntryList();
    for (int k = mark; k < out.size(); k++) {
      reason.add(out.get(k));
    }
    // an explanation may cite an entry more than once; only the distinct ones are measured
    reason.sortUnique(0);
    int[] m = minimiser.minimise(c, entry, reason);
    String key =
        c.getClass().getSimpleName()
            + (entry < 0 ? "/failure" : "/reason")
            + (own ? "" : "/generic");
    long[] counts = minimalityCounts.computeIfAbsent(key, k -> new long[7]);
    if (m == null) {
      counts[5]++;
    } else if (m[1] < 0) {
      counts[4]++;
    } else {
      counts[0]++;
      counts[1] += m[0];
      counts[2] += m[1];
      counts[3] += m[2];
      counts[6] += m[3];
    }
  }

  /**
   * Returns the minimality statistics of the explanations sampled with the system property {@code
   * jacop.lcg.minimality} (every n-th one), per constraint class and kind ({@code Class/reason} or
   * {@code Class/failure}, with {@code /generic} for the generic reason): explanations minimised,
   * their atoms, the atoms propagation needed, the needed atoms a weaker earlier atom replaced,
   * explanations propagation could not use as a whole, explanations that could not be checked, and
   * the needed bound atoms that a weaker bound, not on the trail, could replace.
   *
   * @return seven counts per key, in the order above
   */
  public Map<String, long[]> minimalityStatistics() {
    return minimalityCounts;
  }

  /**
   * Returns the explanation statistics per constraint class (simple name): reasons asked, those
   * given by the generic reason, and the atoms in them; then failures explained, those explained
   * generically, and their atoms; then the reasons and the failures explained by replaying the
   * constraint (counted as its own).
   *
   * @return eight counts per class, in the order above
   */
  public Map<String, long[]> explanationStatistics() {
    return explanationCounts;
  }

  private static void verify(String problem) {
    if (problem != null) {
      throw new IllegalStateException("wrong explanation: " + problem);
    }
  }

  /**
   * Turns a failure into a conflict: the negated atoms, each one not yet in the solver replaced by
   * its own explanation, and the negated solver literal extra unless 0. Returns a false literal of
   * the clause, whose reason is the clause.
   */
  private int conflict(EntryList atoms, int extra, Constraint failedBy) {
    numPending = 0;
    failed = true;
    if (checker != null) {
      clauseSources.clear();
      if (failedBy != null) {
        clauseSources.add(failedBy);
      }
    }
    int seen = nextStamp();
    if (entryStamp.length < trail.size()) {
      entryStamp = Arrays.copyOf(entryStamp, Math.max(trail.size(), 2 * entryStamp.length));
    }
    if (entrySlack.length < trail.size()) {
      entrySlack = Arrays.copyOf(entrySlack, Math.max(trail.size(), 2 * entrySlack.length));
    }
    // the smallest slack each entry is cited with
    int[] slack = entrySlack;
    EntryList inSolver = conflictInSolver;
    inSolver.clear();
    EntryList lits = conflictLits;
    lits.clear();
    if (extra != 0) {
      lits.add(-extra);
    }
    EntryList stack = atoms;
    while (stack.size() > 0) {
      int e = stack.get(stack.size() - 1);
      int eSlack = stack.slack(stack.size() - 1);
      stack.truncate(stack.size() - 1);
      if (entryStamp[e] == seen) {
        slack[e] = Math.min(slack[e], eSlack);
        continue;
      }
      entryStamp[e] = seen;
      slack[e] = eSlack;
      if (inSolver(e)) {
        inSolver.add(e);
      } else {
        int mark = stack.size();
        int more = explainEntry(e, stack);
        if (more != 0) {
          lits.add(-more);
        }
        if (proof != null) {
          proofLemma(e, stack, mark, more);
        }
      }
    }
    if (dropDominated && proof == null) {
      dropDominated(inSolver, slack);
    }
    int[] clause = new int[inSolver.size() + lits.size()];
    int size = 0;
    int distinct = nextStamp();
    for (int k = 0; k < clause.length; k++) {
      int lit;
      if (k < inSolver.size()) {
        int e = inSolver.get(k);
        lit = -atomLit(e, slack[e]);
      } else {
        lit = lits.get(k - inSolver.size());
      }
      int key = 2 * Math.abs(lit) + (lit < 0 ? 1 : 0);
      if (key >= litStamp.length) {
        litStamp = Arrays.copyOf(litStamp, Math.max(key + 1, 2 * litStamp.length));
      }
      if (litStamp[key] != distinct) {
        litStamp[key] = distinct;
        clause[size++] = lit;
      }
    }
    if (size < clause.length) {
      clause = Arrays.copyOf(clause, size);
    }
    if (checker != null) {
      checkClause(clause, "conflict clause");
    }
    if (clause.length == 0) {
      // the explanations, stronger than propagation at the root, prove the model unsatisfiable:
      // the empty clause follows, and so does any clause, here one false literal; the solver
      // backjumps to the root on it and then takes the empty clause
      int any = extra == 0 ? trueAtom() : extra;
      if (any == 0) {
        // nothing is assigned, so no false literal can stand in: a propagator that joined the
        // search at the root (the linear relaxation after its probe) failed there. The solver
        // takes the empty clause at once and answers UNSAT (miplib2003 disctom threw here)
        if (proof != null) {
          proof.add(new int[0], 0, 0);
        }
        sat.addClause();
        pushedReason = null;
        return 0;
      }
      structural.add(new int[0]);
      clause = new int[] {-any};
    }
    if (PROOF_TRACE && proof != null) {
      // the conflict clause as a step of its own, so that a checker names it when it is not rup
      int[] internal = new int[clause.length];
      for (int k = 0; k < clause.length; k++) {
        internal[k] = clause[k] > 0 ? 2 * (clause[k] - 1) : 2 * (-clause[k] - 1) + 1;
      }
      proof.comment("conflict clause of " + store.recentlyFailedConstraint);
      proof.add(internal, 0, internal.length);
    }
    pushedReason = clause;
    return clause[0];
  }

  // a new stamp for entryStamp and litStamp, clearing both when the stamps wrap around
  /**
   * Whether explanations drop the atoms another atom of the same explanation implies, {@code
   * jacop.lcg.dropDominated} (default true): a weaker bound of a variable than its strongest cited
   * bound of the same kind, and a removed value that a cited bound excludes. Explanations that
   * exclude a range of values one value at a time cite the weakest bound removing each (see {@link
   * AtomicTrail#excludedBefore}), so an element over a range of positions cited one index bound per
   * position where the strongest alone implies the rest.
   */
  static final boolean DROP_DOMINATED =
      !"false".equals(System.getProperty("jacop.lcg.dropDominated"));

  private boolean dropDominated = DROP_DOMINATED;

  /**
   * Sets whether explanations drop the atoms another atom of the same explanation implies; the
   * default is {@link #DROP_DOMINATED}.
   *
   * @param on true to drop them
   */
  public void setDropDominated(boolean on) {
    dropDominated = on;
  }

  /** Statistics: atoms {@link #dropDominated} removed from explanations. */
  public long dominatedAtoms;

  // per variable id, for dropDominated: the strongest cited bounds and whether one was kept
  private int[] dominanceStamp = new int[0];
  private int[] strongestGe = new int[0];
  private int[] strongestLe = new int[0];
  private int[] keptBound = new int[0];
  private int dominanceSeen;

  /**
   * Removes from an explanation the atoms another of its atoms implies: of the bounds of one kind
   * on a variable only the strongest stays (once), and a value removal stays only when no cited
   * bound excludes the value. The clause of the explanation is then a subset of the old one, so it
   * stays implied and is stronger.
   *
   * @param list the entries of the explanation
   * @param slackOf the slack of each entry by entry index, or null to read the list's own slacks
   */
  void dropDominated(EntryList list, int[] slackOf) {
    int n = list.size();
    if (n < 2) {
      return;
    }
    if (dominanceStamp.length < vars.length) {
      dominanceStamp = new int[vars.length];
      strongestGe = new int[vars.length];
      strongestLe = new int[vars.length];
      keptBound = new int[vars.length];
      dominanceSeen = 0;
    }
    if (++dominanceSeen == Integer.MAX_VALUE) {
      Arrays.fill(dominanceStamp, 0);
      Arrays.fill(keptBound, 0);
      dominanceSeen = 1;
    }
    int seen = dominanceSeen;
    boolean several = false;
    for (int k = 0; k < n; k++) {
      int e = list.get(k);
      int id = trail.id(trail.variable(e));
      if (dominanceStamp[id] != seen) {
        dominanceStamp[id] = seen;
        strongestGe[id] = Integer.MIN_VALUE;
        strongestLe[id] = Integer.MAX_VALUE;
      } else {
        several = true;
      }
      int kind = trail.kind(e);
      if (list.hasExcludedValue(k)) {
        // a bound cited as the removal of one value implies no bound
        continue;
      }
      if (kind == AtomicTrail.GE) {
        strongestGe[id] = Math.max(strongestGe[id], boundOf(list, k, e, slackOf));
      } else if (kind == AtomicTrail.LE) {
        strongestLe[id] = Math.min(strongestLe[id], boundOf(list, k, e, slackOf));
      }
    }
    if (!several) {
      return;
    }
    int kept = 0;
    for (int k = 0; k < n; k++) {
      int e = list.get(k);
      int id = trail.id(trail.variable(e));
      int kind = trail.kind(e);
      boolean keep;
      if (list.hasExcludedValue(k)) {
        int v = list.excludedValue(k);
        keep = v >= strongestGe[id] && v <= strongestLe[id];
      } else if (kind == AtomicTrail.GE) {
        // bit 1: a lower bound kept, bit 2: an upper bound kept, both at this stamp
        keep = boundOf(list, k, e, slackOf) == strongestGe[id] && (keptBound[id] & 1) == 0;
        if (keep) {
          keptBound[id] |= 1;
        }
      } else if (kind == AtomicTrail.LE) {
        keep = boundOf(list, k, e, slackOf) == strongestLe[id] && (keptBound[id] & 2) == 0;
        if (keep) {
          keptBound[id] |= 2;
        }
      } else {
        int v = trail.value(e);
        keep = v >= strongestGe[id] && v <= strongestLe[id];
      }
      if (keep) {
        if (kept != k) {
          list.move(k, kept);
        }
        kept++;
      }
    }
    for (int k = 0; k < kept; k++) {
      keptBound[trail.id(trail.variable(list.get(k)))] = 0;
    }
    dominatedAtoms += n - kept;
    list.truncate(kept);
  }

  /**
   * Returns the trail of the atoms, for tests in this package.
   *
   * @return the trail
   */
  AtomicTrail trail() {
    return trail;
  }

  // the bound of a cited GE or LE entry, weakened by its slack
  private int boundOf(EntryList list, int k, int e, int[] slackOf) {
    int s = slackOf == null ? list.slack(k) : slackOf[e];
    return trail.kind(e) == AtomicTrail.GE ? trail.value(e) - s : trail.value(e) + s;
  }

  private int nextStamp() {
    if (++stamp == Integer.MAX_VALUE) {
      Arrays.fill(entryStamp, 0);
      Arrays.fill(litStamp, 0);
      stamp = 1;
    }
    return stamp;
  }

  // a literal the solver has true, or 0 when it has assigned nothing
  private int trueAtom() {
    int n = sat.trailSize();
    return n == 0 ? 0 : sat.trailLiteral(n - 1);
  }

  private void apply(int lit) {
    int dimacsVar = Math.abs(lit);
    IntVar x = vars[litVar[dimacsVar]];
    int v = litValue[dimacsVar];
    store.currentConstraint = null;
    if (litKind[dimacsVar] == GE_KIND) {
      if (lit > 0) {
        x.domain.inMin(store.level, x, v);
      } else {
        x.domain.inMax(store.level, x, v - 1);
      }
    } else if (lit > 0) {
      x.domain.in(store.level, x, v, v);
    } else if (x.domain.contains(v)) {
      x.domain.inComplement(store.level, x, v);
    }
  }

  /**
   * Returns the reason of a literal: the conflict clause just returned by {@link #propagate}, or
   * the explanation of the atom pushed as that literal, computed now.
   */
  @Override
  public int[] reason(int lit) {
    if (pushedReason != null && pushedReason[0] == lit) {
      int[] r = pushedReason;
      pushedReason = null;
      return r;
    }
    int e = propagated[Math.abs(lit)];
    if (linear != null && linear.usable(trail.reason(e))) {
      noteOrigin(lit, trail.reason(e));
    }
    EntryList reason = reasonEntries;
    reason.clear();
    if (checker != null) {
      clauseSources.clear();
    }
    liftBefore = sat.trailPosition(lit);
    int extra;
    try {
      extra = explainEntry(e, reason);
      if (deferredAtoms > 0) {
        extra = explainDeferred(reason, extra);
      }
    } finally {
      liftBefore = Integer.MAX_VALUE;
    }
    if (dropDominated && proof == null) {
      dropDominated(reason, null);
    }
    int[] clause = new int[reason.size() + (extra == 0 ? 1 : 2)];
    clause[0] = lit;
    for (int k = 0; k < reason.size(); k++) {
      clause[k + 1] =
          reason.hasExcludedValue(k)
              ? -valueOutLit(reason.get(k), reason.excludedValue(k), sat.trailPosition(lit))
              : -atomLit(reason.get(k), reason.slack(k));
    }
    if (extra != 0) {
      clause[clause.length - 1] = -extra;
    }
    if (checker != null) {
      checkClause(clause, "reason clause");
    }
    reasons++;
    reasonLiterals += clause.length;
    return clause;
  }

  /**
   * Decides on the model's annotation in its runs while it has unfixed variables; otherwise, with
   * activity branching, on the most active unfixed variable, a 0/1 one while any is unfixed (unless
   * the system property {@code jacop.lcg.booleansFirst} is false, which branches on all variables
   * in one order of activity): its value in the last solution when still possible, else the lower
   * half of its domain (the system property {@code jacop.lcg.value} = {@code min} or {@code max}
   * picks its smallest or largest value instead). Without activity branching, leaves the decision
   * to the solver's VSIDS until every literal is assigned, then branches on {@code [x <= min]} of
   * the unfixed variable with the smallest domain.
   */
  @Override
  public int decide() {
    if (branching == Branching.AUTO
        && best == null
        && !activityBranching
        && sat.conflicts >= AUTO_CONFLICTS) {
      activityBranching = true; // no solution yet from the literals: activity until the first one
    }
    if (annotationRun) {
      int lit = annotationDecision();
      if (lit != 0) {
        annotationDecisions++;
        return lit;
      }
      if (completedByAnnotation()) {
        return 0; // modelComplete: the solver offers the assignment as it is
      }
      if (completionBlocker >= 0 && !vars[completionBlocker].singleton()) {
        completionDecisions++;
        // the value of the best solution, as the solver's saved phases would take, else the least
        IntVar x = vars[completionBlocker];
        int v =
            phase != null && x.domain.contains(phase[completionBlocker])
                ? phase[completionBlocker]
                : x.min();
        return assignLit(completionBlocker, v);
      }
    }
    if (activityBranching) {
      if (activityGuide != null && !freeSearch && annotation != null) {
        int lit = guideDecision();
        if (lit != 0) {
          guideDecisions++;
          return lit;
        }
      }
      return activityDecision();
    }
    return 0;
  }

  // the decision level of the last test of completedByAnnotation on the current branch, or -1
  private int completionTested = -1;
  // completedByAnnotation found a model: the unfixed variables take their minimum in checkModel
  private boolean completed;
  // the variable that stopped the last test of completedByAnnotation (a variable of the solver with
  // a constraint that is not entailed), which the next decision fixes, or -1; the test then goes
  // on from completionResume, the store index of that variable, at the next decision level
  private int completionBlocker = -1;
  private int completionResume;
  // the part of the test that completionResume indexes: 0 the store's variables, 1 its Boolean
  // variables, 2 the constraints that the domains do not list
  private int completionPhase;
  // the blockers decided on the current branch since its first test; past COMPLETION_BLOCKERS the
  // test stops for the branch, which the solver's own branching then completes
  private int completionBlocks;
  private static final int COMPLETION_BLOCKERS = 32;

  /** The decisions that fixed a variable that stopped completedByAnnotation. */
  public long completionDecisions;

  /** The models that completedByAnnotation offered without deciding the variables left. */
  public long completedModels;

  // the variables that the callers of onSolution read from the store, which completedByAnnotation
  // must find fixed; null: completedByAnnotation is off
  private Set<Var> mustBeFixed;

  /**
   * Lets the runs of the annotation take the assignment as a model once the annotation has fixed
   * its variables and the variables left are free (see completedByAnnotation). The given variables,
   * those that the solution callback reads from the store (the output variables, for example), must
   * be fixed for that. Off by default: the store then holds a solution with every variable fixed.
   *
   * @param vars the variables that must be fixed, or null to turn it off
   */
  public void setCompletion(Collection<? extends Var> vars) {
    mustBeFixed = vars == null ? null : Collections.newSetFromMap(new IdentityHashMap<>());
    if (vars != null) {
      mustBeFixed.addAll(vars);
    }
  }

  /**
   * Returns whether the assignment is a model once the annotation (and the output variables after
   * it) has fixed its variables: every variable still unfixed is an integer variable of the solver
   * with no constraint of the store that is not entailed, so any of its values satisfies the store,
   * and the solver's clauses then need none of them ({@link CdclSolver#clausesSatisfied}, tested by
   * the solver). Without the test the activity branching decided those variables one decision level
   * at a time: on a_card_trick_1 (first_fail, satisfaction), 1,014 decisions on 0/1 variables whose
   * constraints all became clauses, after 29 decisions of the annotation, where the search without
   * learning stops after its annotation (37 nodes). Not with a proof, whose solution must give
   * every variable.
   *
   * <p>The linear relaxation does not count: its rows are combinations of constraints of the model,
   * which hold once those are entailed. A variable of the solver with a constraint that is not
   * entailed stops the test, and the next decision fixes it at its minimum, the value it would take
   * in the model; the test then goes on from that variable at the next decision level, since a
   * variable that passed stays fixed or free of constraints that are not entailed as the domains
   * narrow. On ship-schedule 6Ships (fixed search) the LP and a product {@code x * 1 = z} of two
   * variables left after the annotation kept every one of 588 solutions from being taken, so the
   * search decided 444 other free variables one decision level at a time for each (267,279 of the
   * 272,286 decisions). After 32 such decisions on a branch the test stops for the branch, and the
   * solver's own branching (saved phases) decides the rest, as it does when a variable that the
   * solver does not hold or a printed variable is unfixed: on roster chicroster_dataset_large_20
   * the blockers never ran out and fixing each at its minimum, 2.4 million decisions, replaced the
   * saved phases of the best solution (98 -> 99 at 240 s). So the blockers are decided only while
   * they pay: after 256 of them, at most 64 for each model they completed (5.6 on 6Ships).
   *
   * <p>The test takes the store's variables, then its Boolean variables, which the store's variable
   * array does not hold, then the constraints that no domain lists (those that watch values or
   * literals, such as a long LinearBool, which watches only a prefix of its variables): a variable
   * of such a constraint that is not entailed is not free. With the array alone an open Boolean
   * variable under a propagator ({@code b <-> (2 * b <= v)}, a LinearBool with one variable twice)
   * passed, and the solver printed an assignment that is no solution.
   */
  private static boolean allFixed(Collection<? extends Var> variables) {
    for (Var v : variables) {
      if (!v.singleton()) {
        return false;
      }
    }
    return true;
  }

  private boolean completedByAnnotation() {
    int level = sat.decisionLevel();
    if (mustBeFixed == null
        || proof != null
        || lns != null
        || objective >= 0 && !vars[objective].singleton()
        || completionTested >= 0 && completionTested <= level && completionBlocker < 0) {
      completionBlocker = -1;
      return false;
    }
    boolean resumed = completionBlocker >= 0;
    int from = resumed ? completionResume : 0;
    int phase = resumed ? completionPhase : 0;
    completionBlocker = -1;
    if (!resumed) {
      completionBlocks = 0;
    }
    completionTested = level;
    if (!resumed && !allFixed(mustBeFixed)) {
      // a printed variable need not be one of the store's variables (the Boolean b of
      // bool2int(b, i) is printed while the store holds only i), so it is tested here
      return false;
    }
    if (phase == 0) {
      for (int k = from; k < store.size(); k++) {
        if (!freeOfConstraints(store.vars[k], 0, k)) {
          return false;
        }
      }
      phase = 1;
      from = 0;
    }
    if (refreshCompletionScope()) {
      phase = 1; // the indices of a resumed test do not hold any more
      from = 0;
    }
    if (phase == 1) {
      // the store's variable array has no Boolean variables
      for (int k = from; k < completionBooleans.length; k++) {
        if (!freeOfConstraints(completionBooleans[k], 1, k)) {
          return false;
        }
      }
      phase = 2;
      from = 0;
    }
    // the constraints in no domain's constraint list: a variable of such a constraint that is not
    // entailed is not free, whether the constraint watches one of its values or not yet
    for (int k = from; k < completionWatchers.length; k++) {
      Constraint c = completionWatchers[k];
      if (c.isEntailed()) {
        continue;
      }
      for (Var v : completionWatcherScopes[k]) {
        if (!v.singleton()) {
          if (v instanceof IntVar x && idOf(x) >= 0 && !mustBeFixed.contains(v)) {
            block(x, 2, k);
          }
          return false;
        }
      }
    }
    completed = true;
    return true;
  }

  /**
   * Whether a variable leaves the assignment a model: it is fixed, or an integer variable of the
   * solver, not printed, whose domain lists no constraint that is not entailed. Otherwise a
   * variable of the solver becomes the blocker, to resume from at the given phase and index.
   */
  private boolean freeOfConstraints(Var v, int phase, int k) {
    if (v == null || v.singleton()) {
      return true;
    }
    if (!(v instanceof IntVar x) || idOf(x) < 0 || mustBeFixed.contains(v)) {
      return false;
    }
    for (Constraint c : v.dom().constraints()) {
      if (!c.isEntailed() && !(c instanceof LinearRelaxation)) {
        block(x, phase, k);
        return false;
      }
    }
    return true;
  }

  private void block(IntVar x, int phase, int k) {
    if (++completionBlocks <= COMPLETION_BLOCKERS
        && (completionDecisions < 256 || completionDecisions <= 64 * completedModels)) {
      completionBlocker = idOf(x);
      completionPhase = phase;
      completionResume = k;
    }
  }

  // the Boolean variables of the store (which its variable array does not hold) and the constraints
  // in no domain's constraint list (they watch values or literals, or are unlisted) with their
  // scopes, for completedByAnnotation
  private BooleanVar[] completionBooleans = new BooleanVar[0];
  private Constraint[] completionWatchers = new Constraint[0];
  private Var[][] completionWatcherScopes = new Var[0][];
  // the store's variables, constraints and unlisted constraints and the encoded constraints
  private final int[] completionScopeCounts = {-1, -1, -1, -1};

  /**
   * Takes the Boolean variables and the constraints that the domains do not list again when the
   * store has new variables or constraints or the solver has encoded constraints since.
   *
   * @return whether they were taken again
   */
  private boolean refreshCompletionScope() {
    int[] counts = {
      store.variablesHashMap.size(),
      store.numberConstraints(),
      store.unlistedConstraints().size(),
      encodedConstraints.size()
    };
    if (Arrays.equals(counts, completionScopeCounts)) {
      return false;
    }
    System.arraycopy(counts, 0, completionScopeCounts, 0, counts.length);
    List<BooleanVar> booleans = new ArrayList<>();
    for (Var v : store.variablesHashMap.values()) {
      if (v instanceof BooleanVar b) {
        booleans.add(b);
      }
    }
    completionBooleans = booleans.toArray(new BooleanVar[0]);
    Set<Constraint> watchers = new LinkedHashSet<>(store.unlistedConstraints());
    watchers.addAll(store.watchedLiteralConstraints());
    for (int i = 0; i < store.size(); i++) {
      watchers.addAll(store.valueWatchers(store.vars[i]));
    }
    for (BooleanVar b : completionBooleans) {
      watchers.addAll(store.valueWatchers(b));
    }
    // constraints that the solver encoded as clauses, which clausesSatisfied tests
    encodedConstraints.forEach(watchers::remove);
    watchers.removeIf(c -> c instanceof LinearRelaxation);
    completionWatchers = watchers.toArray(new Constraint[0]);
    completionWatcherScopes = new Var[completionWatchers.length][];
    for (int k = 0; k < completionWatchers.length; k++) {
      completionWatcherScopes[k] = completionWatchers[k].arguments().toArray(new Var[0]);
    }
    return true;
  }

  @Override
  public boolean modelComplete() {
    if (completed) {
      completedModels++;
    }
    return completed;
  }

  /** The next decision of the selection that starts the activity runs, or 0 when it has none. */
  private int guideDecision() {
    Var v = activityGuide.getChoiceVariable(0);
    if (v == null) {
      return 0;
    }
    int i = idOf(v);
    if (i < 0 || vars[i].singleton()) {
      return 0;
    }
    int value = activityGuide.getChoiceValue();
    return vars[i].domain.contains(value) ? assignLit(i, value) : 0;
  }

  // decideLast scans the variables in lastOrder[0, lastSize), moving the fixed ones past lastSize;
  // lastLevelSize[k] is lastSize when the scan first ran at decision level lastLevel[k], restored
  // when search backtracks below that level (the scan over all variables at each decision took
  // 48 % of skill-allocation's run time)
  private int[] lastOrder;
  private int lastSize;
  private int[] lastLevel = new int[16];
  private int[] lastLevelSize = new int[16];
  private int numLastLevels;

  /**
   * Without activity branching, once the solver has assigned every literal, branches on {@code [x
   * <= min]} of the unfixed variable with the smallest domain.
   */
  @Override
  public int decideLast() {
    if (activityBranching || !structural.isEmpty()) {
      return 0;
    }
    if (lastOrder == null || lastOrder.length != vars.length) {
      lastOrder = new int[vars.length];
      lastSize = 0;
      for (int i = 0; i < vars.length; i++) {
        if (vars[i] != null && !unused[i]) {
          lastOrder[lastSize++] = i;
        }
      }
      numLastLevels = 0;
    }
    int level = sat.decisionLevel();
    if (numLastLevels == 0 || lastLevel[numLastLevels - 1] < level) {
      if (numLastLevels == lastLevel.length) {
        lastLevel = Arrays.copyOf(lastLevel, 2 * numLastLevels);
        lastLevelSize = Arrays.copyOf(lastLevelSize, 2 * numLastLevels);
      }
      lastLevel[numLastLevels] = level;
      lastLevelSize[numLastLevels++] = lastSize;
    }
    int localBest = -1;
    int bestSize = Integer.MAX_VALUE;
    int size = lastSize;
    for (int p = 0; p < size; ) {
      int i = lastOrder[p];
      IntVar x = vars[i];
      if (x.singleton()) {
        // fixed at this level or below: out of the scan until a backtrack below the level
        lastOrder[p] = lastOrder[--size];
        lastOrder[size] = i;
        continue;
      }
      p++;
      if (!unused[i]) {
        int n = x.getSize();
        if (n < bestSize || (n == bestSize && i < localBest)) {
          localBest = i;
          bestSize = n;
        }
      }
    }
    lastSize = size;
    if (localBest < 0) {
      return 0;
    }
    searchDecisions++;
    return -geLit(localBest, vars[localBest].min() + 1);
  }

  // the heap of a variable: lateHeap for a late variable, else wide for one that is not 0/1
  private void rebuildHeap(VarHeap h) {
    int[] members = new int[activity.length];
    int n = 0;
    for (int i = 0; i < activity.length; i++) {
      if (h.contains(i)) {
        members[n++] = i;
      }
    }
    h.rebuild(members, n);
  }

  private VarHeap heapOf(int i) {
    if (late[i]) {
      return lateHeap;
    }
    return split && wideRoot[i] ? wide : heap;
  }

  // takes the fixed variables off the top of a heap, to be put back on backtracking
  private void popFixed(VarHeap h) {
    while (!h.isEmpty() && vars[h.max()].singleton()) {
      if (numPopped == popped.length) {
        popped = Arrays.copyOf(popped, 2 * numPopped);
        poppedLevel = Arrays.copyOf(poppedLevel, 2 * numPopped);
      }
      popped[numPopped] = h.removeMax();
      poppedLevel[numPopped++] = sat.decisionLevel();
    }
  }

  private int activityDecision() {
    popFixed(heap);
    popFixed(wide);
    VarHeap h = heap.isEmpty() ? wide : heap;
    if (h.isEmpty()) {
      popFixed(lateHeap);
      h = lateHeap;
      if (h.isEmpty()) {
        return 0;
      }
    }
    int i = h.max();
    if (lastConflict
        && conflictVar >= 0
        && !vars[conflictVar].singleton()
        && heapOf(conflictVar) == h) {
      i = conflictVar; // last-conflict branching (Lecoutre et al. 2009)
    }
    conflictVar = -1;
    decisionVar = i;
    if (RucopTrace.DECISIONS) {
      String from = h == wide ? "wide" : "late";
      RucopTrace.line(
          "%% ACT "
              + i
              + " "
              + vars[i].id()
              + " "
              + activity[i]
              + " heap="
              + (h == heap ? "heap" : from));
    }
    if (late[i]) {
      lateDecisions++;
    }
    IntVar x = vars[i];
    searchDecisions++;
    if (phase != null && x.domain.contains(phase[i])) {
      return assignLit(i, phase[i]);
    }
    if (phase == null
        && targetSet != null
        && i < targetSet.length
        && targetSet[i]
        && x.domain.contains(targetValue[i])) {
      targetDecisions++;
      return assignLit(i, targetValue[i]);
    }
    return switch (valueChoice) {
      case "max" -> geLit(i, x.max());
      case "split" -> -geLit(i, (int) (x.min() + ((long) x.max() - x.min()) / 2 + 1));
      default -> -geLit(i, x.min() + 1);
    };
  }

  /**
   * Sets the variables that no constraint uses, such as the variables a reformulation of the model
   * replaced: they are never branched on, and a solution gives them their least value. Set them
   * before solving, and impose no constraint on them afterwards.
   *
   * @param vs the unused variables
   */
  public void setUnusedVariables(Iterable<? extends Var> vs) {
    for (Var v : vs) {
      int i = idOf(v);
      if (i >= 0 && !unused[i]) {
        unused[i] = true;
        for (VarHeap h : new VarHeap[] {heap, wide, lateHeap}) {
          if (h.contains(i)) {
            h.remove(i);
          }
        }
      }
    }
  }

  /**
   * Sets the variables branched on by activity only after every other variable is fixed, such as
   * variables defined by a constraint from the others. Set them before solving.
   *
   * @param defined the variables to branch on last
   */
  public void setLateVariables(Iterable<? extends Var> defined) {
    for (Var v : defined) {
      int i = idOf(v);
      if (i >= 0 && !late[i]) {
        VarHeap h = heapOf(i);
        late[i] = true;
        lateVariables++;
        if (h.contains(i)) {
          h.remove(i);
          lateHeap.insert(i);
        }
      }
    }
  }

  private void bump(int i) {
    bumpedAt[i] = sat.conflicts;
    if (sat.conflicts != activityConflicts) {
      activityConflicts = sat.conflicts;
      activityInc /= 0.95;
    }
    if ((activity[i] += activityInc) > 1e100) {
      for (int k = 0; k < activity.length; k++) {
        activity[k] *= 1e-100;
      }
      activityInc *= 1e-100;
    }
    heapOf(i).increased(i);
  }

  /**
   * The annotation's next decision as a literal, or 0 when it has fixed all its variables or
   * chooses something that is not an atom of the store's integer variables.
   */
  private int annotationDecision() {
    int from = numAnnotationIndices > 0 ? annotationIndex[numAnnotationIndices - 1] : 0;
    if (from == ANNOTATION_DONE) {
      return 0;
    }
    Var v = annotation.getChoiceVariable(from);
    PrimitiveConstraint c = v == null ? annotation.getChoiceConstraint(from) : null;
    if (numAnnotationIndices > 0
        && annotationLevel[numAnnotationIndices - 1] == sat.decisionLevel()) {
      numAnnotationIndices--; // a later index at the same level replaces it
    }
    if (numAnnotationIndices == annotationIndex.length) {
      int n = Math.max(16, 2 * numAnnotationIndices);
      annotationIndex = Arrays.copyOf(annotationIndex, n);
      annotationLevel = Arrays.copyOf(annotationLevel, n);
    }
    annotationIndex[numAnnotationIndices] =
        v != null || c != null ? annotation.getIndex() : ANNOTATION_DONE;
    annotationLevel[numAnnotationIndices++] = sat.decisionLevel();
    if (c instanceof MirroredChoice mc) {
      // an element of a set variable out of the set first (outdomain)
      int i = idOf(mc.mirrored().decisionVariable(mc.value()));
      return i < 0 ? 0 : assignLit(i, mc.holds() ? 1 : 0);
    }
    if (v instanceof Mirrored m) {
      // the left branch on a set variable's element is that the element is in the set
      int i = idOf(m.decisionVariable(annotation.getChoiceValue()));
      return i < 0 ? 0 : assignLit(i, 1);
    }
    if (v != null) {
      int i = idOf(v);
      if (i < 0) {
        return 0;
      }
      int value = annotation.getChoiceValue();
      return vars[i].domain.contains(value) ? assignLit(i, value) : 0;
    }
    if (!(c instanceof LinearExplainable l)) {
      return 0;
    }
    LinearForm f = l.linearForm();
    if (f == null || f.vars().length != 1 || Math.abs(f.weights()[0]) != 1) {
      return 0;
    }
    int i = idOf(f.vars()[0]);
    if (i < 0) {
      return 0;
    }
    long w = f.weights()[0];
    long bound = w * f.c(); // the relation on x itself, with LE and GE swapped for -x
    int relation = f.relation();
    if (w < 0 && relation == LinearForm.LE) {
      relation = LinearForm.GE;
    } else if (w < 0 && relation == LinearForm.GE) {
      relation = LinearForm.LE;
    }
    IntDomain d = vars[i].domain;
    if (bound < d.min() || bound > d.max()) {
      return 0;
    }
    int b = (int) bound;
    return switch (relation) {
      case LinearForm.LE -> b < d.max() ? -geLit(i, b + 1) : 0;
      case LinearForm.GE -> b > d.min() ? geLit(i, b) : 0;
      case LinearForm.EQ -> d.contains(b) ? eqVar(i, b) : 0;
      default -> d.contains(b) ? -eqVar(i, b) : 0;
    };
  }

  /**
   * The decision that x = v, for v in the domain of an unfixed x: [x <= v] when v is its smallest
   * value and [x >= v] when v is its largest, which fix x as [x = v] would without creating that
   * literal and its clauses, else [x = v].
   */
  private int assignLit(int i, int v) {
    IntDomain d = vars[i].domain;
    if (v == d.min()) {
      return -geLit(i, v + 1);
    }
    if (v == d.max()) {
      return geLit(i, v);
    }
    // transient until a clause cites it: a refuted decision is a learnt unit (see keep)
    int lit = eqEntryVar(i, v);
    if (transientLit[lit]) {
      if (lit >= decisionEq.length) {
        decisionEq = Arrays.copyOf(decisionEq, Math.max(lit + 1, 2 * decisionEq.length));
      }
      decisionEq[lit] = true;
    }
    return lit;
  }

  private int idOf(Var v) {
    if (!(v instanceof IntVar x) || x.singleton()) {
      return -1;
    }
    int i = trail.id(x);
    return i >= 0 && i < vars.length && vars[i] == x ? i : -1;
  }

  /**
   * Records a solution. When minimising, it then rejects the model with the clause that the
   * objective is smaller, unless the objective is at its smallest value.
   */
  @Override
  public boolean checkModel(int[] model) {
    solution = new int[vars.length];
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] != null) {
        // an unused variable, or one with no constraint left that is not entailed, takes its min
        if (!vars[i].singleton() && !unused[i] && !completed) {
          throw new IllegalStateException(vars[i] + " is not fixed in a model");
        }
        solution[i] = vars[i].min();
      }
    }
    completed = false;
    // under core-guided search a solution need not improve on the best one
    boolean improving = objective < 0 || best == null || solution[objective] < best[objective];
    if (proof != null && improving) {
      logSolution();
    }
    if (onSolution != null && improving) {
      onSolution.run();
    }
    if (restartsAfterSolution) {
      restartsAfterSolution = false;
      sat.setRestarts(true);
    }
    if (objective < 0 && enumerated != null) {
      // the literals first, so that the linking clauses of a new [x = v] come before the clause
      blockedSolutions++;
      structural.add(blockingClause());
      if (onBlocked != null) {
        onBlocked.run();
      }
      return false;
    }
    if (objective < 0) {
      return true;
    }
    if (improving) {
      lastImprovement = sat.now();
      improvedInRun = true;
      best = solution;
      phase = solution;
      if (branching == Branching.AUTO) {
        activityBranching = false; // the solver's saved phases now hold this solution
      }
      solutions++;
      if (lns != null) {
        lns.solution();
      }
      if (solutions >= runSolutionLimit && !coreMode) {
        solutionStopped = true;
        sat.interrupt();
      }
    }
    if (coreMode) {
      return true;
    }
    if (improving && jumpsArmed) {
      // a streak of solutions in one run of branch and bound that each took few conflicts: stop
      // it for jumps below the best solution. Solutions further apart are left alone, as jumps
      // that run out of conflicts only cost time there
      runSolutions = sat.conflicts - lastSolutionConflicts <= JUMP_FAST ? runSolutions + 1 : 1;
      lastSolutionConflicts = sat.conflicts;
      if (runSolutions >= jumpAfter) {
        jumpRequested = true;
        sat.interrupt();
      }
    }
    int v = solution[objective];
    if (v <= rootMin[objective]) {
      return true;
    }
    // the literal first, so that its linking clauses come before the bound
    int lit = geLit(objective, v);
    structural.add(new int[] {-lit}); // objective <= v - 1
    return false;
  }
}
