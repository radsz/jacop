/*
 * AdaptiveLns.java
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

package org.jacop.search.lns;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.function.IntToDoubleFunction;
import org.jacop.constraints.AbstractElement;
import org.jacop.constraints.Alldifferent;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.LinearForms;
import org.jacop.constraints.Routes;
import org.jacop.constraints.Subcircuit;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.diffn.Nooverlap;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.LinearForm;

/**
 * Adaptive large neighbourhood search: chooses which variables a run of a search fixes to their
 * values in the best solution, so that the run searches the neighbourhood made of the other
 * variables. The neighbourhoods come from the model:
 *
 * <ul>
 *   <li>{@link Kind#RANDOM}: variables chosen at random;
 *   <li>{@link Kind#GRAPH}: variables close to each other in the graph of the constraints, grown
 *       from a random variable;
 *   <li>{@link Kind#PROPAGATION}: propagation-guided (Perron, Shaw and Furnon, CP 2004): variables
 *       are fixed one batch at a time, each batch among those whose domains the last one reduced
 *       most, until few enough are left free;
 *   <li>{@link Kind#OBJECTIVE}: grown in the graph from the terms of a linear objective that cost
 *       most in the best solution;
 *   <li>{@link Kind#CONSTRAINTS}: all the variables of constraints chosen at random (CP-SAT's
 *       random constraints neighbourhood);
 *   <li>{@link Kind#SCHEDULING}: the tasks of the cumulative and unary resources that start in a
 *       window of time of the best solution, the window placed at random;
 *   <li>{@link Kind#PACKING}: the rectangles of a non-overlap constraint placed nearest to one
 *       chosen at random in the best solution (CP-SAT's packing neighbourhoods);
 *   <li>{@link Kind#ROUTES} and {@link Kind#RELATED}: with vehicle routes ({@link Routes}, imposed
 *       or given by {@link #addRoutes(Routes)}, or the successors of a {@link Circuit} or {@link
 *       Subcircuit}, a giant tour), the customers of whole routes, or customers near each other,
 *       removed from the best solution and reinserted by the run (see {@link RouteNeighbourhoods}
 *       and {@link SuccessorRoutes}).
 *   <li>{@link Kind#BLOCKS}: whole groups of variables given by {@link #addGroups(IntVar[][],
 *       double[])}, such as the blocks of a Dantzig-Wolfe decomposition, chosen by roulette on
 *       their weights (the blocks whose column in the fractional master is far from 1 first).
 *   <li>{@link Kind#LINES}: the scopes of random all-different constraints, with the variables that
 *       constraints of at most five variables tie to them and to no other all-different scope; on a
 *       round-robin schedule, whole rounds with their venues and travels.
 * </ul>
 *
 * <p>A neighbourhood made of variables that the runs do not fix (a task's start defined by the
 * model, a successor that is not a decision) relaxes the decision variables nearest to them in the
 * graph of the constraints.
 *
 * <p>Each kind has its own share of free variables, raised after a run that explored its whole
 * neighbourhood and lowered after a run cut by its limit, so that about half of the runs finish (as
 * in CP-SAT). The kinds are chosen by roulette on a moving average of how often their runs improved
 * the best solution (adaptive LNS, Ropke and Pisinger 2006).
 *
 * <p>The engine calls {@link #solution()} at each improving solution, while the store holds it,
 * {@link #neighbourhood()} before a run and {@link #outcome(Outcome)} after it.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class AdaptiveLns {

  /** The kinds of neighbourhood. */
  public enum Kind {
    /** Variables chosen at random. */
    RANDOM,
    /** Variables close in the constraint graph. */
    GRAPH,
    /** Propagation-guided. */
    PROPAGATION,
    /** Grown from the costly terms of the objective. */
    OBJECTIVE,
    /** The variables of random constraints. */
    CONSTRAINTS,
    /** The tasks that start in a window of time. */
    SCHEDULING,
    /** Rectangles near each other. */
    PACKING,
    /** The customers of whole vehicle routes, near each other. */
    ROUTES,
    /** Customers related by the cost of the arcs between them (Shaw removal). */
    RELATED,
    /**
     * The tasks that start in a window of time, with the tasks after it free to start earlier: a
     * shift to the left of the schedule after the window.
     */
    SHIFT,
    /** Whole groups of variables, such as the blocks of a decomposition. */
    BLOCKS,
    /**
     * The variables of random all-different constraints, with the variables that small constraints
     * tie to them alone: whole rounds of a round-robin schedule, with their venues and travels.
     */
    LINES,
    /**
     * A whole new assignment of some variables proposed by a heuristic from the best solution, such
     * as a schedule of the tasks built by a genetic algorithm; the other variables are free.
     */
    PROPOSALS,
    /**
     * Relaxation-induced: the variables whose value in the best solution differs from their value
     * in the solution of the linear relaxation are free, the others fixed (RINS, E. Danna, E.
     * Rothberg and C. Le Pape, Exploring relaxation induced neighborhoods to improve MIP solutions,
     * Mathematical Programming 102, 2005); free variables are added at random up to the share of
     * the kind, and the farthest from the relaxation are kept when there are more.
     */
    RINS
  }

  // the value of each variable in the solution of the linear relaxation, NaN when it has none
  private IntToDoubleFunction lpValue;

  /**
   * Gives the {@link Kind#RINS} neighbourhood the values of the variables in a solution of the
   * linear relaxation.
   *
   * @param values the value of the variable of each index, or NaN when unknown
   * @return this
   */
  public AdaptiveLns setLpValues(IntToDoubleFunction values) {
    lpValue = values;
    return this;
  }

  // the variables that disagree with the relaxation relaxed, the farthest first, then random
  // ones up to relaxed
  private boolean[] rinsRelax(int relaxed) {
    if (lpValue == null) {
      return randomRelax(relaxed);
    }
    int[] order = freeOrder();
    double[] distance = new double[vars.length];
    int known = 0;
    for (int i : order) {
      double v = lpValue.applyAsDouble(i);
      if (Double.isNaN(v)) {
        distance[i] = -1;
      } else {
        distance[i] = Math.abs(v - incumbent[i]);
        known++;
      }
    }
    if (known == 0) {
      return randomRelax(relaxed);
    }
    Integer[] sorted = new Integer[order.length];
    for (int k = 0; k < order.length; k++) {
      sorted[k] = order[k];
    }
    // stable: ties (the agreeing variables, and those without a value) stay in random order
    Arrays.sort(sorted, (a, b) -> Double.compare(rinsKey(distance[b]), rinsKey(distance[a])));
    boolean[] relax = new boolean[vars.length];
    for (int k = 0; k < relaxed && k < sorted.length; k++) {
      relax[sorted[k]] = true;
    }
    return relax;
  }

  private static double rinsKey(double distance) {
    return distance > 1e-6 ? distance : 0;
  }

  /** Proposes new values of some variables from their values in the best solution. */
  @FunctionalInterface
  public interface Proposer {
    /**
     * A proposal.
     *
     * @param incumbent the values of the proposer's variables in the best solution
     * @return their proposed values, or null for none
     */
    int[] propose(int[] incumbent);
  }

  // the proposer, its variables as indices of vars, and the values of the last proposal
  private Proposer proposer;
  private int[] proposerVars = new int[0];
  // the values given to the proposer for its variables outside the neighbourhoods
  private int[] proposerValue = new int[0];
  private int[] proposal;

  /** How a run in a neighbourhood ended. */
  public enum Outcome {
    /** The run found a better solution. */
    IMPROVED,
    /** The run explored the whole neighbourhood without a better solution. */
    EXHAUSTED,
    /** The run reached its limit without a better solution. */
    LIMIT
  }

  /** Constraints with more variables than this do not connect variables in the graph. */
  static final int MAX_ARITY = 128;

  /**
   * Constraints with more variables than this do not lead from a variable that runs do not fix to
   * the decision variables near it.
   */
  static final int NEAR_ARITY = 8;

  /** Constraints of at most this many variables tie a task's companions to it. */
  static final int COMPANION_ARITY = 3;

  /** Constraints of at most this many variables tie variables to an all-different scope. */
  static final int LINE_ARITY = 5;

  /** The most decision variables that a variable runs do not fix stands for. */
  static final int MAX_NEAR = 16;

  /** The failed batches after which a propagation-guided neighbourhood stops fixing variables. */
  static final int MAX_FAILURES = 32;

  /** The nearest customers each node of a circuit keeps for Shaw removal. */
  static final int NEAR_COUNT = 32;

  /** The fewest nodes of a circuit worth routes. */
  static final int MIN_CIRCUIT = 4;

  /** Circuits with more nodes than this get no costs, so Shaw removal follows the routes. */
  static final int MAX_COST_NODES = 4096;

  // the largest number of partners a customer of a route removes with it
  static final int MAX_PARTNERS = 3;

  private static final double FIRST_SHARE = 0.2;
  private static final double MAX_SHARE = 0.95;
  private static final double SHARE_STEP = 1.15;
  // route removal also frees the links between routes and depots (CHANGELOG): with identical
  // vehicles and the symmetry breaking "vehicle k unused implies vehicle k + 1 unused", a route
  // other than the last cannot be emptied while the routes after it keep their vehicles. XCSP 2024
  // VRP_LC-10-05-20-s3 at 600 s: 267, 288, 269 over three seeds instead of 288, 289, 288 (the
  // better solutions use one vehicle fewer)
  private static final boolean DEPOT_LINKS =
      !"false".equals(System.getProperty("jacop.lns.depotLinks"));

  private static final double DECAY = 0.2;
  private static final double FLOOR = 0.1;

  private final Store store;
  private final IntVar[] vars;
  private final IntVar cost;
  private final Random random;
  private final Kind[] kinds;

  // values of the variables and of the objective's terms in the best solution
  private final int[] incumbent;
  private boolean hasIncumbent;

  // the graph: variable nodes (the first vars.length are the variables of the neighbourhoods) and
  // constraint nodes
  private IntVar[] nodes;
  private int[][] varCons;
  private int[][] conVars;
  private int[] seenVar;
  private int[] seenCon;
  private int stamp;
  // the objective's linear terms, as nodes, their weights and values in the best solution
  private int[] terms = new int[0];
  private long[] termWeights = new long[0];
  private int[] termValues = new int[0];
  private int[] termMin = new int[0];
  private int[] termMax = new int[0];
  // the tasks of the resources (nodes of their start, duration and resource)
  private int[][] tasks = new int[0][];
  // the rectangles of non-overlap constraints, as nodes of x, y, width and height (-1 - value for a
  // constant), one array per constraint
  private int[][][] packings = new int[0][][];
  // the nodes whose values in the best solution the neighbourhoods read, and those values
  private int[] watched = new int[0];
  private int[] nodeValue;
  // the decision variables each node stands for, computed when first needed
  private int[][] near;
  // the walk distance of each node to the nearest decision variable over constraints of at most
  // NEAR_ARITY variables and over all constraints (Integer.MAX_VALUE for none), computed when first
  // needed: a walk of nearWalk expands only nodes on a shortest path to a decision variable
  private int[] nearSmall;
  private int[] nearAll;
  // the levels of the walk of nearWalk and the decision variables it found
  private int[] walkLevel;
  private int[] walkNext;
  private int[] walkFound;
  private Map<Var, Integer> nodeOf;
  // the vehicle routes of the model
  private final List<RouteStructure> routings = new ArrayList<>();
  private final List<Routes> imposedRoutes = new ArrayList<>();
  private final List<Constraint> imposedCircuits = new ArrayList<>();

  /** The number of routings built from successor lists that no circuit holds. */
  private int inferredRoutes;

  // the groups of variables of the BLOCKS kind, as indices of decision variables, and their weights
  private int[][] groups = new int[0][];
  private double[] groupWeight = new double[0];
  // the scopes of the all-different constraints of the LINES kind, as nodes, and whether a node
  // is in one of them
  private int[][] lines = new int[0][];
  private boolean[] inLine = new boolean[0];
  // the variables that are successors of a circuit among the routings
  private final boolean[] successorVar;

  private final double[] share;
  private final double[] score;
  private final long[] runs;
  private final long[] improvements;
  private Kind last;
  private final boolean[] disabled;

  private long totalRuns;
  private long totalImproved;

  /**
   * Creates the neighbourhoods over the given variables. The graph of the constraints is read now,
   * so it is created at the root, before the search.
   *
   * @param store the store with the model.
   * @param vars the variables that runs fix; usually the decision variables of the model.
   * @param cost the variable minimised, or null; its linear definition guides {@link
   *     Kind#OBJECTIVE}.
   * @param random the source of randomness.
   */
  public AdaptiveLns(Store store, IntVar[] vars, IntVar cost, Random random) {
    this.store = store;
    // each variable once, so that the first nodes of the graph are the variables
    this.vars = new LinkedHashSet<>(Arrays.asList(vars)).toArray(new IntVar[0]);
    this.cost = cost;
    this.random = random;
    this.kinds = Kind.values();
    incumbent = new int[this.vars.length];
    share = new double[kinds.length];
    score = new double[kinds.length];
    runs = new long[kinds.length];
    improvements = new long[kinds.length];
    disabled = new boolean[kinds.length];
    Arrays.fill(share, FIRST_SHARE);
    Arrays.fill(score, 1.0);
    buildGraph();
    for (Routes r : imposedRoutes) {
      addRoutes(r);
    }
    imposedRoutes.clear();
    successorVar = new boolean[this.vars.length];
    for (Constraint c : imposedCircuits) {
      if (c instanceof Circuit k) {
        addCircuit(k.successors(), k.offset());
      } else if (c instanceof Subcircuit k) {
        addCircuit(k.successors(), 1);
      }
    }
    imposedCircuits.clear();
  }

  /**
   * Adds the successors of routes that no circuit constraint holds, such as an all-different list
   * where a node may point to itself and other constraints exclude subtours, for the {@link
   * Kind#ROUTES} and {@link Kind#RELATED} neighbourhoods. A list already held by an imposed circuit
   * is skipped. It is called before the first solution.
   *
   * @param successors the successor of each node.
   * @param offset the value of the first node.
   * @return this object.
   */
  public AdaptiveLns addSuccessors(IntVar[] successors, int offset) {
    for (RouteStructure known : routings) {
      if (known instanceof SuccessorRoutes r && r.sameSuccessors(successors)) {
        return this;
      }
    }
    // a permutation reads as successors too; a successor indexes a list of variables over the
    // nodes, such as the start times in visit[next[i]] = visit[i] + d[i]
    int indexing = 0;
    for (IntVar x : successors) {
      for (Constraint c : x.constraintsWithWatches()) {
        if ((c instanceof ElementVariable || c instanceof ElementVariableFast)
            && ((AbstractElement) c).index() == x) {
          indexing++;
          break;
        }
      }
    }
    if (2 * indexing >= successors.length) {
      int before = routings.size();
      addCircuit(successors, offset);
      inferredRoutes += routings.size() - before;
    }
    return this;
  }

  /**
   * The routes of a circuit's successors; their costs come from element constraints over a
   * successor and a list of integers (the distance from the node to each next node), preferring the
   * one whose value is a term of the objective.
   */
  private void addCircuit(IntVar[] x, int offset) {
    int n = x.length;
    if (n < MIN_CIRCUIT) {
      return;
    }
    // a model numbered from 0 posts its subcircuit on copies x[v] = y[v] + shift of its successors
    // y, which are the search variables and the indexes of the arc costs
    IntVar[] y = new IntVar[n];
    long shift = searchCopies(x, y);
    int yOffset = (int) (offset - shift);
    int[] varIndex = new int[n];
    boolean any = false;
    for (int v = 0; v < n; v++) {
      Integer node = y[v] == null ? null : nodeOf.get(y[v]);
      varIndex[v] = node != null && node < vars.length ? node : -1;
      any |= varIndex[v] >= 0 && !x[v].singleton();
    }
    if (!any) {
      return;
    }
    Set<Integer> objectiveTerms = new HashSet<>();
    for (int t : terms) {
      objectiveTerms.add(t);
    }
    long[][] localCost = new long[n][];
    boolean found = false;
    for (int v = 0; v < n && n <= MAX_COST_NODES; v++) {
      int[] list = null;
      int listOffset = 0;
      for (Constraint c : y[v] == null ? List.<Constraint>of() : y[v].constraintsWithWatches()) {
        if (!(c instanceof AbstractElement e) || e.index() != y[v]) {
          continue;
        }
        int[] values;
        IntVar value;
        if (c instanceof ElementInteger ei) {
          values = ei.values();
          value = ei.value();
        } else if (c instanceof ElementIntegerFast ef) {
          values = ef.values();
          value = ef.value();
        } else {
          continue;
        }
        Integer valueNode = nodeOf.get(value);
        boolean objective = valueNode != null && objectiveTerms.contains(valueNode);
        if (list == null || objective) {
          list = values;
          listOffset = e.indexOffset();
          if (objective) {
            break;
          }
        }
      }
      if (list != null) {
        localCost[v] = new long[n];
        for (int w = 0; w < n; w++) {
          // node w is the value w + yOffset of y, read at w + yOffset - listOffset - 1
          int k = w + yOffset - listOffset - 1;
          localCost[v][w] = k >= 0 && k < list.length ? list[k] : Long.MAX_VALUE;
        }
        found = true;
      }
    }
    SuccessorRoutes r =
        new SuccessorRoutes(x, offset, varIndex, found ? localCost : null, NEAR_COUNT);
    r.setPartners(routePartners(y, yOffset));
    if (r.customerCount() > 1) {
      routings.add(r);
      for (int i : varIndex) {
        if (i >= 0) {
          successorVar[i] = true;
        }
      }
    }
  }

  /**
   * Finds the nodes that must share a route: a model labels the nodes of a route, as the vehicle
   * that visits them, with an element {@code label[y[v]] = label[v]} over the successors y, and
   * states that two nodes have equal labels (a pickup and its delivery). Groups larger than {@link
   * #MAX_PARTNERS} + 1 nodes (a label fixed for many nodes) are left out.
   *
   * @param y the successors, null where a successor has no search variable.
   * @param offset the number of the first node.
   * @return the partners of each node.
   */
  private int[][] routePartners(IntVar[] y, int offset) {
    int n = y.length;
    int[][] partners = new int[n][0];
    // the label variables of each array, by node
    Map<Object, IntVar[]> labels = new LinkedHashMap<>();
    for (int v = 0; v < n; v++) {
      if (y[v] == null) {
        continue;
      }
      for (Constraint c : y[v].constraintsWithWatches()) {
        IntVar[] list;
        IntVar value;
        int listOffset;
        if (c instanceof ElementVariable e && e.index() == y[v]) {
          list = e.variables();
          value = e.value();
          listOffset = e.indexOffset();
        } else if (c instanceof ElementVariableFast e && e.index() == y[v]) {
          list = e.variables();
          value = e.value();
          listOffset = e.indexOffset();
        } else {
          continue;
        }
        // node w is the value w + offset of y, read at w + offset - listOffset - 1
        int k = v + offset - listOffset - 1;
        if (list.length != n || k < 0 || k >= n || list[k] != value) {
          continue;
        }
        IntVar[] byNode = labels.computeIfAbsent(list[0], key -> new IntVar[n]);
        byNode[v] = value;
      }
    }
    for (IntVar[] byNode : labels.values()) {
      Map<IntVar, Integer> nodeOfLabel = new IdentityHashMap<>();
      int[] parent = new int[n];
      for (int v = 0; v < n; v++) {
        parent[v] = v;
        if (byNode[v] != null) {
          Integer w = nodeOfLabel.putIfAbsent(byNode[v], v);
          if (w != null) {
            union(parent, v, w);
          }
        }
      }
      for (int v = 0; v < n; v++) {
        if (byNode[v] == null || byNode[v].singleton()) {
          continue;
        }
        for (Constraint c : byNode[v].constraintsWithWatches()) {
          LinearForm f = c.arguments().size() == 2 ? LinearForms.of(c) : null;
          if (f != null
              && f.relation() == LinearForm.EQ
              && f.vars().length == 2
              && f.c() == 0
              && f.weights()[0] == -f.weights()[1]) {
            Integer w = nodeOfLabel.get(f.vars()[f.vars()[0] == byNode[v] ? 1 : 0]);
            if (w != null) {
              union(parent, v, w);
            }
          }
        }
      }
      Map<Integer, List<Integer>> groups = new LinkedHashMap<>();
      for (int v = 0; v < n; v++) {
        if (byNode[v] != null && !byNode[v].singleton()) {
          groups.computeIfAbsent(find(parent, v), key -> new ArrayList<>()).add(v);
        }
      }
      for (List<Integer> g : groups.values()) {
        if (g.size() < 2 || g.size() > MAX_PARTNERS + 1) {
          continue;
        }
        for (int v : g) {
          int[] p = partners[v];
          int[] more = g.stream().mapToInt(Integer::intValue).filter(w -> w != v).toArray();
          int[] all = Arrays.copyOf(p, p.length + more.length);
          System.arraycopy(more, 0, all, p.length, more.length);
          partners[v] = all;
        }
      }
    }
    return partners;
  }

  private static int find(int[] parent, int v) {
    while (parent[v] != v) {
      parent[v] = parent[parent[v]];
      v = parent[v];
    }
    return v;
  }

  private static void union(int[] parent, int v, int w) {
    parent[find(parent, v)] = find(parent, w);
  }

  /**
   * Finds the search variables y of a circuit's successors x. They are x itself when some x[v] is a
   * search variable. Otherwise they are the variables of which x are copies x[v] = y[v] + shift,
   * for one shift common to all v, read from two-variable linear equations: MiniZinc posts the
   * subcircuit of successors numbered from 0 on y + 1. A successor fixed at the root may have no
   * copy (y[v] null).
   *
   * @param x the successors of the circuit.
   * @param y filled with the search variables, null where there is none.
   * @return the shift, 0 when y is x or no successor is a copy.
   */
  private long searchCopies(IntVar[] x, IntVar[] y) {
    for (IntVar v : x) {
      Integer node = nodeOf.get(v);
      if (node != null && node < vars.length) {
        System.arraycopy(x, 0, y, 0, x.length);
        return 0;
      }
    }
    long shift = 0;
    for (int v = 0; v < x.length; v++) {
      long s = copyShift(x[v], y, v);
      if (s == 0 && !x[v].singleton() || s != 0 && shift != 0 && s != shift) {
        Arrays.fill(y, null);
        return 0;
      }
      if (s != 0) {
        shift = s;
      }
    }
    return shift;
  }

  // the shift s of x = y[v] + s for a search variable y[v] linked to x by a two-variable equation,
  // or 0 when there is none
  private long copyShift(IntVar x, IntVar[] y, int v) {
    for (Constraint c : x.constraintsWithWatches()) {
      LinearForm f = c.arguments().size() == 2 ? LinearForms.of(c) : null;
      if (f == null || f.relation() != LinearForm.EQ || f.vars().length != 2) {
        continue;
      }
      int k = f.vars()[0] == x ? 0 : 1;
      IntVar other = f.vars()[1 - k];
      Integer otherNode = nodeOf.get(other);
      long wx = f.weights()[k];
      // wx * x - wx * other = c: x = other + c / wx
      if (f.vars()[k] == x
          && other != x
          && otherNode != null
          && otherNode < vars.length
          && (wx == 1 || wx == -1)
          && f.weights()[1 - k] == -wx
          && f.c() != 0) {
        y[v] = other;
        return f.c() * wx;
      }
    }
    return 0;
  }

  /**
   * Adds vehicle routes for the {@link Kind#ROUTES} and {@link Kind#RELATED} neighbourhoods, from a
   * {@link Routes} that need not be imposed (its literals are variables of the store). Routes
   * imposed in the store are added by the constructor. It is called before the first solution.
   *
   * @param routes the routes.
   * @return this object.
   */
  public AdaptiveLns addRoutes(Routes routes) {
    for (RouteStructure known : routings) {
      if (known instanceof RouteNeighbourhoods arcs && arcs.sameAs(routes)) {
        return this;
      }
    }
    int[] literalNode = new int[routes.literals.length];
    boolean searched = false;
    for (int k = 0; k < literalNode.length; k++) {
      Integer node = nodeOf.get(routes.literals[k]);
      literalNode[k] = node == null ? -1 : node;
      searched |= node != null && node < vars.length;
    }
    if (!searched) {
      // arcs that are none of the variables, such as the Booleans the FlatZinc front end adds over
      // the successors of a giant tour: the circuit itself gives the routes
      return this;
    }
    long[] termCost = new long[nodes.length];
    for (int k = 0; k < terms.length; k++) {
      termCost[terms[k]] += termWeights[k];
    }
    RouteNeighbourhoods r =
        new RouteNeighbourhoods(routes, literalNode, termCost, conVars, varCons, vars.length);
    if (r.customerCount() > 1) {
      routings.add(r);
    }
    return this;
  }

  /**
   * Adds groups of variables for the {@link Kind#BLOCKS} neighbourhood, which relaxes whole groups
   * chosen by roulette on their weights. A variable that the runs do not fix stands for the
   * decision variables nearest to it; a group that stands for none is dropped. It is called before
   * the first solution.
   *
   * @param groupVars the variables of each group.
   * @param weights the weight of each group; a group of weight 0 is dropped.
   * @return this object.
   */
  public AdaptiveLns addGroups(IntVar[][] groupVars, double[] weights) {
    if (groupVars.length != weights.length) {
      throw new IllegalArgumentException("one weight per group");
    }
    List<int[]> kept = new ArrayList<>();
    List<Double> keptWeight = new ArrayList<>();
    for (int g = 0; g < groupVars.length; g++) {
      Set<Integer> members = new LinkedHashSet<>();
      for (IntVar x : groupVars[g]) {
        Integer node = nodeOf.get(x);
        if (node != null) {
          for (int d : near(node)) {
            members.add(d);
          }
        }
      }
      if (!members.isEmpty() && weights[g] > 0) {
        kept.add(members.stream().mapToInt(Integer::intValue).toArray());
        keptWeight.add(weights[g]);
      }
    }
    groups = kept.toArray(new int[0][]);
    groupWeight = keptWeight.stream().mapToDouble(Double::doubleValue).toArray();
    return this;
  }

  /**
   * Stops using a kind of neighbourhood. {@link Kind#PROPAGATION} propagates the store between
   * runs, which a search that keeps its own view of the root (lazy clause generation) may not
   * allow. {@link Kind#RANDOM} cannot be turned off, so at least one kind stays.
   *
   * @param kind the kind.
   * @return this object.
   */
  public AdaptiveLns disable(Kind kind) {
    if (kind != Kind.RANDOM) {
      disabled[kind.ordinal()] = true;
    }
    return this;
  }

  /**
   * Adds a heuristic that proposes new values of some variables from their values in the best
   * solution ({@link Kind#PROPOSALS}). A proposal fixes those variables to the proposed values and
   * leaves every other variable free, for the search to complete.
   *
   * @param xs the variables of the proposals; those that are not variables of the neighbourhoods
   *     are left to the search, and the proposer gets their smallest value
   * @param p the heuristic
   * @return this object, unchanged when none of them is a variable of the neighbourhoods
   */
  public AdaptiveLns setProposer(IntVar[] xs, Proposer p) {
    Map<IntVar, Integer> at = new IdentityHashMap<>();
    for (int i = 0; i < vars.length; i++) {
      at.put(vars[i], i);
    }
    int[] idx = new int[xs.length];
    int found = 0;
    for (int k = 0; k < xs.length; k++) {
      Integer i = at.get(xs[k]);
      // a variable that is not among them (fixed, or defined by others) is left to the search
      idx[k] = i == null ? -1 : i;
      found += i == null ? 0 : 1;
    }
    if (found == 0) {
      return this;
    }
    proposer = p;
    proposerVars = idx;
    proposerValue = new int[xs.length];
    for (int k = 0; k < xs.length; k++) {
      proposerValue[k] = xs[k].min();
    }
    return this;
  }

  /**
   * Returns whether the neighbourhoods follow vehicle routes (route and related removal).
   *
   * @return true when the variables hold the successors or arcs of routes.
   */
  public boolean hasRoutes() {
    return !routings.isEmpty();
  }

  /**
   * Returns whether some routes come from a circuit, a subcircuit or vehicle routes of the model,
   * and not only from successor lists given to {@link #addSuccessors(IntVar[], int)}.
   *
   * @return true when routes other than inferred successor lists are known.
   */
  public boolean hasModelRoutes() {
    return routings.size() > inferredRoutes;
  }

  /** The routing structures, for tests. */
  List<RouteStructure> routings() {
    return routings;
  }

  /** Records the best solution; called while the store holds it, with every variable fixed. */
  public void solution() {
    for (int i = 0; i < vars.length; i++) {
      incumbent[i] = vars[i].value();
    }
    for (int k = 0; k < terms.length; k++) {
      termValues[k] = nodes[terms[k]].value();
    }
    for (int u : watched) {
      // a variable that no constraint of the solver uses may be left unfixed
      nodeValue[u] = nodes[u].singleton() ? nodes[u].value() : nodes[u].min();
    }
    for (RouteStructure r : routings) {
      r.solution();
    }
    hasIncumbent = true;
  }

  /**
   * Records as the best solution one given by values rather than held by the store: the solution
   * that another search found before this one, which the store no longer admits once the search
   * must improve on it. Nothing is recorded when a variable of the neighbourhoods, a node they
   * read, or a variable of the vehicle routes, has no value given and is not fixed.
   *
   * @param xs variables of the store
   * @param values their values in the solution
   * @return true when the solution was recorded
   */
  public boolean solution(IntVar[] xs, int[] values) {
    Map<IntVar, Integer> valueOf = new IdentityHashMap<>();
    for (int k = 0; k < xs.length; k++) {
      valueOf.put(xs[k], values[k]);
    }
    int[] given = new int[nodes.length];
    boolean[] known = new boolean[nodes.length];
    for (int u = 0; u < nodes.length; u++) {
      Integer v = valueOf.get(nodes[u]);
      if (v != null) {
        given[u] = v;
        known[u] = true;
      } else if (nodes[u].singleton()) {
        given[u] = nodes[u].value();
        known[u] = true;
      }
    }
    for (int i = 0; i < vars.length; i++) {
      if (!known[i]) {
        return false;
      }
    }
    for (int k = 0; k < terms.length; k++) {
      if (!known[terms[k]]) {
        return false;
      }
    }
    for (RouteStructure r : routings) {
      if (!r.knows(valueOf)) {
        return false;
      }
    }
    // the routes are read from the given values: LCG hands its best solution over to free search
    // without learning, which must improve on it. Without them a model with routes started its
    // neighbourhoods only once free search found a better solution from scratch: CVRPLIB X-n110-k13
    // (giant tour of the 2015 Challenge model) at 600 s never ran a neighbourhood before 490 s
    for (RouteStructure r : routings) {
      r.solution(valueOf);
    }
    System.arraycopy(given, 0, incumbent, 0, vars.length);
    for (int k = 0; k < terms.length; k++) {
      termValues[k] = given[terms[k]];
    }
    for (int u : watched) {
      nodeValue[u] = known[u] ? given[u] : nodes[u].min();
    }
    hasIncumbent = true;
    return true;
  }

  /**
   * Returns whether a solution was recorded, so that neighbourhoods can be built.
   *
   * @return true after the first {@link #solution()}.
   */
  public boolean ready() {
    return hasIncumbent && vars.length > 0;
  }

  /**
   * Chooses the next neighbourhood. It is called at the root of the search, between runs; the
   * propagation-guided kind propagates in a level of its own, removed before it returns.
   *
   * @return the indices of the variables to fix to their values in the best solution, which {@link
   *     #value(int)} gives.
   */
  public int[] neighbourhood() {
    return neighbourhood(choose());
  }

  private static final boolean SHIFT_ON = Boolean.getBoolean("org.jacop.lns.shift");

  // the variables that the last neighbourhood bounds from above by their values instead of fixing
  private int[] bounded = new int[0];

  /**
   * Returns the variables that the last {@link #neighbourhood()} neither fixes nor relaxes but
   * bounds from above by their values in the best solution, {@link #value(int)}: the tasks after
   * the window of a {@link Kind#SHIFT} neighbourhood, which may start earlier.
   *
   * @return their indices, empty for the other kinds
   */
  public int[] upperBounded() {
    return bounded;
  }

  /** The next neighbourhood of the given kind, which the tests choose. */
  int[] neighbourhood(Kind kind) {
    last = kind;
    bounded = new int[0];
    proposal = null;
    if (kind == Kind.PROPOSALS) {
      runs[kind.ordinal()]++;
      totalRuns++;
      return proposed();
    }
    runs[kind.ordinal()]++;
    totalRuns++;
    int free = 0;
    for (IntVar x : vars) {
      if (!x.singleton()) {
        free++;
      }
    }
    if (kind == Kind.ROUTES || kind == Kind.RELATED) {
      return fixedOutside(routeRelax(kind));
    }
    int relaxed = Math.max(2, (int) Math.round(share[kind.ordinal()] * free));
    if (relaxed >= free) {
      return new int[0];
    }
    boolean[] relax =
        switch (kind) {
          case RANDOM -> randomRelax(relaxed);
          case GRAPH -> graphRelax(relaxed, false);
          case OBJECTIVE -> graphRelax(relaxed, true);
          case CONSTRAINTS -> constraintsRelax(relaxed);
          case SCHEDULING -> schedulingRelax(relaxed);
          case SHIFT -> shiftRelax(relaxed);
          case PACKING -> packingRelax(relaxed);
          case BLOCKS -> blocksRelax(relaxed);
          case LINES -> linesRelax(relaxed);
          case RINS -> rinsRelax(relaxed);
          default -> null;
        };
    if (relax == null) {
      return propagationGuided(relaxed);
    }
    return fixedOutside(relax);
  }

  /**
   * Returns the value that a variable is fixed to: its value in the best solution.
   *
   * @param i the index of the variable.
   * @return its value in the best solution.
   */
  public int value(int i) {
    return proposal != null && proposal[i] != Integer.MIN_VALUE ? proposal[i] : incumbent[i];
  }

  /**
   * The neighbourhood of a proposal: its variables fixed to the proposed values, every other
   * variable free. Without a proposal, a random neighbourhood.
   */
  private int[] proposed() {
    int[] current = new int[proposerVars.length];
    for (int k = 0; k < current.length; k++) {
      int i = proposerVars[k];
      current[k] = i >= 0 ? incumbent[i] : proposerValue[k];
    }
    int[] values = proposer.propose(current);
    if (values == null) {
      // nothing better to propose: the run is a random neighbourhood
      int free = 0;
      for (IntVar x : vars) {
        if (!x.singleton()) {
          free++;
        }
      }
      int relaxed = Math.max(2, (int) Math.round(share[Kind.RANDOM.ordinal()] * free));
      return relaxed >= free ? new int[0] : fixedOutside(randomRelax(relaxed));
    }
    proposal = new int[vars.length];
    Arrays.fill(proposal, Integer.MIN_VALUE);
    for (int k = 0; k < values.length; k++) {
      if (proposerVars[k] >= 0) {
        proposal[proposerVars[k]] = values[k];
      }
    }
    int[] fixed = new int[proposerVars.length];
    int m = 0;
    for (int i : proposerVars) {
      if (i >= 0 && !vars[i].singleton()) {
        fixed[m++] = i;
      }
    }
    return Arrays.copyOf(fixed, m);
  }

  /**
   * Returns the variables of the neighbourhoods.
   *
   * @return the variables, in the order of the indices.
   */
  public IntVar[] variables() {
    return vars.clone();
  }

  /**
   * Reports how the run in the last neighbourhood ended.
   *
   * @param outcome the outcome.
   */
  public void outcome(Outcome outcome) {
    if (last == null) {
      return;
    }
    int k = last.ordinal();
    double reward = outcome == Outcome.IMPROVED ? 1.0 : 0.0;
    score[k] = (1 - DECAY) * score[k] + DECAY * (reward + FLOOR);
    switch (outcome) {
      case IMPROVED -> {
        improvements[k]++;
        totalImproved++;
      }
      case EXHAUSTED -> share[k] = Math.min(MAX_SHARE, share[k] * SHARE_STEP);
      case LIMIT -> share[k] = Math.max(1e-4, share[k] / SHARE_STEP);
    }
    last = null;
  }

  /**
   * Returns the number of runs in neighbourhoods so far.
   *
   * @return the number of runs.
   */
  public long runs() {
    return totalRuns;
  }

  /**
   * Returns the number of runs that improved the best solution.
   *
   * @return the number of improving runs.
   */
  public long improved() {
    return totalImproved;
  }

  /**
   * Returns the runs and improvements of each kind, for statistics.
   *
   * @return text such as {@code RANDOM 10/2 0.21}: runs, improving runs and share of free
   *     variables.
   */
  public String statistics() {
    StringBuilder b = new StringBuilder();
    for (Kind k : kinds) {
      if (!b.isEmpty()) {
        b.append(", ");
      }
      int i = k.ordinal();
      b.append(k)
          .append(' ')
          .append(runs[i])
          .append('/')
          .append(improvements[i])
          .append(' ')
          .append(String.format(Locale.ROOT, "%.3f", share[i]));
    }
    return b.toString();
  }

  private Kind choose() {
    double total = 0;
    for (Kind k : kinds) {
      if (enabled(k)) {
        total += score[k.ordinal()];
      }
    }
    double r = random.nextDouble() * total;
    Kind chosen = Kind.RANDOM;
    for (Kind k : kinds) {
      if (enabled(k)) {
        chosen = k;
        r -= score[k.ordinal()];
        if (r < 0) {
          break;
        }
      }
    }
    return chosen;
  }

  private boolean enabled(Kind k) {
    if (disabled[k.ordinal()]) {
      return false;
    }
    return switch (k) {
      case OBJECTIVE -> terms.length > 0;
      case CONSTRAINTS -> conVars.length > 0;
      case SCHEDULING -> tasks.length > 1;
      case SHIFT -> SHIFT_ON && tasks.length > 1;
      case PACKING -> packings.length > 0;
      case BLOCKS -> groups.length > 1;
      case LINES -> lines.length > 1;
      case ROUTES, RELATED -> !routings.isEmpty();
      case PROPOSALS -> proposer != null;
      case RINS -> lpValue != null;
      default -> true;
    };
  }

  /**
   * Returns whether a kind of neighbourhood can be used: it is not turned off and the model has
   * what it needs (a linear objective, constraints, resources or rectangles).
   *
   * @param kind the kind.
   * @return true when {@link #neighbourhood()} may choose it.
   */
  public boolean usable(Kind kind) {
    return enabled(kind);
  }

  /** Relaxes the decision variables that a node stands for; returns how many it relaxed. */
  private int relaxNode(int u, boolean[] relax) {
    int n = 0;
    for (int d : near(u)) {
      if (!relax[d] && !vars[d].singleton()) {
        relax[d] = true;
        n++;
      }
    }
    return n;
  }

  /**
   * The decision variables a node stands for: itself when it is one; otherwise those met first by a
   * breadth-first walk from it over constraints of at most {@link #NEAR_ARITY} variables, or, when
   * that walk meets none, over the other constraints of the graph, at most {@link #MAX_NEAR}.
   */
  int[] near(int u) {
    if (u < vars.length) {
      return new int[] {u};
    }
    if (near[u] != null) {
      return near[u];
    }
    if (nodes[u].singleton()) {
      // a constant stands for nothing; walking from it would reach unrelated variables
      return new int[0];
    }
    int[] found = nearWalk(u, NEAR_ARITY);
    if (found.length == 0) {
      found = nearWalk(u, Integer.MAX_VALUE);
    }
    near[u] = found;
    return found;
  }

  /**
   * The decision variables a breadth-first walk from u meets first, over constraints of at most
   * arity variables, in the order the walk meets them (at most MAX_NEAR of them, spread over that
   * order). The walk skips the nodes on no shortest path from u to a decision variable: they lead
   * to none of those found, and a node that does is first met from a node on such a path, as is
   * every constraint it is met through, so the order is that of the walk over all nodes. On
   * rcpsp-wet-diverse j60_19_6 (287,666 variables) the whole walk visited about a million
   * constraint memberships to find one variable four levels away, 61 % of the -f run.
   */
  private int[] nearWalk(int u, int arity) {
    int[] dist = arity == NEAR_ARITY ? nearSmall : nearAll;
    if (dist == null) {
      dist = distances(arity);
      if (arity == NEAR_ARITY) {
        nearSmall = dist;
      } else {
        nearAll = dist;
      }
    }
    int d = dist[u];
    if (d == Integer.MAX_VALUE) {
      return new int[0];
    }
    if (walkLevel == null) {
      walkLevel = new int[nodes.length];
      walkNext = new int[nodes.length];
      walkFound = new int[vars.length];
    }
    stamp++;
    int[] level = walkLevel;
    int[] next = walkNext;
    int[] found = walkFound;
    int levelSize = 1;
    int nf = 0;
    level[0] = u;
    seenVar[u] = stamp;
    for (int depth = 1; levelSize > 0 && nf == 0; depth++) {
      int nextSize = 0;
      for (int k = 0; k < levelSize; k++) {
        for (int c : varCons[level[k]]) {
          if (seenCon[c] == stamp || conVars[c].length > arity) {
            continue;
          }
          seenCon[c] = stamp;
          for (int w : conVars[c]) {
            if (seenVar[w] != stamp) {
              if (w < vars.length) {
                seenVar[w] = stamp;
                found[nf++] = w;
              } else if (dist[w] == d - depth) {
                seenVar[w] = stamp;
                next[nextSize++] = w;
              }
            }
          }
        }
      }
      int[] t = level;
      level = next;
      next = t;
      levelSize = nextSize;
    }
    if (nf > MAX_NEAR) {
      // a deterministic choice of the nearest ones, spread over the list
      int[] some = new int[MAX_NEAR];
      for (int k = 0; k < MAX_NEAR; k++) {
        some[k] = found[(int) ((long) k * nf / MAX_NEAR)];
      }
      return some;
    }
    return Arrays.copyOf(found, nf);
  }

  /**
   * The walk distance of every node to the nearest decision variable over constraints of at most
   * arity variables: 0 for a decision variable, Integer.MAX_VALUE when it meets none.
   */
  private int[] distances(int arity) {
    int[] dist = new int[nodes.length];
    Arrays.fill(dist, Integer.MAX_VALUE);
    int[] queue = new int[nodes.length];
    boolean[] taken = new boolean[conVars.length];
    int tail = 0;
    for (int v = 0; v < vars.length; v++) {
      dist[v] = 0;
      queue[tail++] = v;
    }
    for (int head = 0; head < tail; head++) {
      int v = queue[head];
      for (int c : varCons[v]) {
        if (taken[c] || conVars[c].length > arity) {
          continue;
        }
        taken[c] = true;
        for (int w : conVars[c]) {
          if (dist[w] == Integer.MAX_VALUE) {
            dist[w] = dist[v] + 1;
            queue[tail++] = w;
          }
        }
      }
    }
    return dist;
  }

  /** The number of nodes of the graph: the decision variables first, then the others, for tests. */
  int nodeCount() {
    return nodes.length;
  }

  /** The nodes of each constraint of the graph, for tests. */
  int[][] constraintNodes() {
    return conVars;
  }

  /** Relaxes all the variables of constraints chosen at random until enough are relaxed. */
  private boolean[] constraintsRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    int count = 0;
    int[] order = shuffled(conVars.length);
    for (int k = 0; k < order.length && count < relaxed; k++) {
      for (int u : conVars[order[k]]) {
        count += relaxNode(u, relax);
      }
    }
    return relax;
  }

  /**
   * Relaxes the tasks that start in a window of time of the best solution: the tasks in the order
   * of their starts from one chosen at random, and then those before it, until enough decision
   * variables are relaxed. Tasks on any resource count, so that work can move between resources.
   */
  private boolean[] schedulingRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    Integer[] order = new Integer[tasks.length];
    for (int t = 0; t < tasks.length; t++) {
      order[t] = t;
    }
    Arrays.sort(order, (a, b) -> Integer.compare(nodeValue[tasks[a][0]], nodeValue[tasks[b][0]]));
    int first = random.nextInt(order.length);
    int count = 0;
    for (int k = first; k < order.length && count < relaxed; k++) {
      count += relaxTask(tasks[order[k]], relax);
    }
    for (int k = first - 1; k >= 0 && count < relaxed; k--) {
      count += relaxTask(tasks[order[k]], relax);
    }
    return relax;
  }

  /**
   * Relaxes the tasks that start from a time chosen at random in the best solution on, in order of
   * start, until enough decision variables are relaxed; the decision variables of the tasks after
   * them (their starts and durations) are bounded by their values from above, so that the schedule
   * after the window can move to the left as a block of the same order or better.
   */
  private boolean[] shiftRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    Integer[] order = new Integer[tasks.length];
    for (int t = 0; t < tasks.length; t++) {
      order[t] = t;
    }
    Arrays.sort(order, (a, b) -> Integer.compare(nodeValue[tasks[a][0]], nodeValue[tasks[b][0]]));
    int first = random.nextInt(order.length);
    int count = 0;
    int k = first;
    for (; k < order.length && count < relaxed; k++) {
      count += relaxTask(tasks[order[k]], relax);
    }
    boolean[] after = new boolean[vars.length];
    int n = 0;
    for (; k < order.length; k++) {
      for (int u : tasks[order[k]]) {
        if (u >= 0 && u < vars.length && !relax[u] && !after[u] && !vars[u].singleton()) {
          after[u] = true;
          n++;
        }
      }
    }
    int[] b = new int[n];
    n = 0;
    for (int i = 0; i < vars.length; i++) {
      if (after[i]) {
        relax[i] = true;
        b[n++] = i;
      }
    }
    bounded = b;
    return relax;
  }

  private int relaxTask(int[] task, boolean[] relax) {
    int n = 0;
    for (int u : task) {
      if (u >= 0) {
        n += relaxNode(u, relax);
        n += relaxCompanions(u, relax);
      }
    }
    return n;
  }

  /**
   * Relaxes the decision variables that share a constraint of at most {@link #COMPANION_ARITY}
   * variables with a node of a task or rectangle: what the schedule ties to it, such as a due time
   * that the objective counts. Without them every cargo run of the structural kinds was exhausted
   * at once: the rows end + c &lt;= reclaim stayed fixed (found by the cargo thread).
   */
  private int relaxCompanions(int u, boolean[] relax) {
    int n = 0;
    for (int c : varCons[u]) {
      if (conVars[c].length > COMPANION_ARITY) {
        continue;
      }
      for (int w : conVars[c]) {
        if (w != u) {
          n += w < vars.length ? relaxNode(w, relax) : 0;
        }
      }
    }
    return n;
  }

  /**
   * Relaxes the rectangles of a non-overlap constraint nearest, in the best solution, to one chosen
   * at random, nearest first, until enough decision variables are relaxed.
   */
  private boolean[] packingRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    int[][] rects = packings[random.nextInt(packings.length)];
    int n = rects.length;
    long[] cx = new long[n];
    long[] cy = new long[n];
    for (int i = 0; i < n; i++) {
      cx[i] = 2L * valueOf(rects[i][0]) + valueOf(rects[i][2]);
      cy[i] = 2L * valueOf(rects[i][1]) + valueOf(rects[i][3]);
    }
    int seed = random.nextInt(n);
    Integer[] order = new Integer[n];
    double[] dist = new double[n];
    for (int i = 0; i < n; i++) {
      order[i] = i;
      // the Chebyshev distance of the centres, so that the region is a square
      dist[i] = Math.max(Math.abs(cx[i] - cx[seed]), Math.abs(cy[i] - cy[seed]));
    }
    Arrays.sort(order, (a, b) -> Double.compare(dist[a], dist[b]));
    int count = 0;
    for (int k = 0; k < n && count < relaxed; k++) {
      count += relaxTask(rects[order[k]], relax);
    }
    return relax;
  }

  /**
   * Relaxes whole groups, each chosen by roulette on the weights of the groups not chosen yet,
   * until enough decision variables are relaxed.
   */
  private boolean[] blocksRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    boolean[] chosen = new boolean[groups.length];
    double left = 0;
    for (double w : groupWeight) {
      left += w;
    }
    int count = 0;
    for (int k = 0; k < groups.length && count < relaxed; k++) {
      double r = random.nextDouble() * left;
      int g = -1;
      for (int h = 0; h < groups.length; h++) {
        if (!chosen[h]) {
          g = h;
          r -= groupWeight[h];
          if (r < 0) {
            break;
          }
        }
      }
      chosen[g] = true;
      left -= groupWeight[g];
      for (int d : groups[g]) {
        if (!relax[d] && !vars[d].singleton()) {
          relax[d] = true;
          count++;
        }
      }
    }
    return relax;
  }

  /** The value of a node in the best solution, or the constant coded as -1 - value. */
  private int valueOf(int u) {
    return u >= 0 ? nodeValue[u] : -1 - u;
  }

  /** The numbers 0 to n - 1 in random order. */
  private int[] shuffled(int n) {
    int[] order = new int[n];
    for (int i = 0; i < n; i++) {
      order[i] = i;
    }
    for (int i = n - 1; i > 0; i--) {
      int j = random.nextInt(i + 1);
      int t = order[i];
      order[i] = order[j];
      order[j] = t;
    }
    return order;
  }

  /**
   * Removes customers from the routes of one routing structure, its share of the customers; all
   * variables are relaxed when that removes every customer.
   */
  private boolean[] routeRelax(Kind kind) {
    boolean[] relax = new boolean[vars.length];
    RouteStructure r = routings.get(random.nextInt(routings.size()));
    double s = share[kind.ordinal()];
    boolean[] removed =
        kind == Kind.ROUTES ? r.routeRemoval(s, random) : r.relatedRemoval(s, random);
    int count = 0;
    for (boolean b : removed) {
      if (b) {
        count++;
      }
    }
    if (count >= r.customerCount()) {
      Arrays.fill(relax, true);
      return relax;
    }
    if (r instanceof SuccessorRoutes successors) {
      // the other variables follow from the successors; the circuits over the same nodes (the
      // predecessors, the tours of other scenarios) lose the same customers
      for (int i = 0; i < vars.length; i++) {
        relax[i] = !successorVar[i];
      }
      for (RouteStructure other : routings) {
        if (other instanceof SuccessorRoutes tour) {
          if (tour.size() == successors.size()) {
            tour.relax(removed, relax);
          } else {
            for (IntVar x : tour.successors()) {
              Integer node = nodeOf.get(x);
              if (node != null && node < vars.length) {
                relax[node] = true;
              }
            }
          }
        }
      }
      relaxDepotLinks(kind, successors, relax);
      return relax;
    }
    r.relax(removed, relax);
    return relax;
  }

  // frees the links between the routes and their depots in a route removal (DEPOT_LINKS)
  private static void relaxDepotLinks(Kind kind, SuccessorRoutes successors, boolean[] relax) {
    if (kind == Kind.ROUTES && DEPOT_LINKS) {
      successors.relaxDepotLinks(relax);
    }
  }

  private boolean[] randomRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    int[] order = freeOrder();
    for (int i = 0; i < relaxed && i < order.length; i++) {
      relax[order[i]] = true;
    }
    return relax;
  }

  /** The variables not fixed at the root, in random order. */
  private int[] freeOrder() {
    int[] order = new int[vars.length];
    int n = 0;
    for (int i = 0; i < vars.length; i++) {
      if (!vars[i].singleton()) {
        order[n++] = i;
      }
    }
    order = Arrays.copyOf(order, n);
    for (int i = n - 1; i > 0; i--) {
      int j = random.nextInt(i + 1);
      int t = order[i];
      order[i] = order[j];
      order[j] = t;
    }
    return order;
  }

  /**
   * Relaxes the variables met first by a breadth-first walk of the constraint graph, from a random
   * variable or from a costly term of the objective. A walk that runs out of nodes starts again
   * from a new seed.
   */
  private boolean[] graphRelax(int relaxed, boolean objective) {
    boolean[] relax = new boolean[vars.length];
    stamp++;
    int[] queue = new int[nodes.length];
    int head = 0;
    int tail = 0;
    int count = 0;
    int[] order = freeOrder();
    int nextSeed = 0;
    while (count < relaxed) {
      if (head == tail) {
        int seed = objective ? costlyTerm() : -1;
        if (seed < 0 || seenVar[seed] == stamp) {
          while (nextSeed < order.length && seenVar[order[nextSeed]] == stamp) {
            nextSeed++;
          }
          if (nextSeed == order.length) {
            break;
          }
          seed = order[nextSeed];
        }
        seenVar[seed] = stamp;
        queue[tail++] = seed;
      }
      int v = queue[head++];
      if (v < vars.length && !vars[v].singleton() && !relax[v]) {
        relax[v] = true;
        count++;
      }
      int[] cs = varCons[v];
      // the constraints are visited from a random one, so that equal walks differ
      int start = cs.length == 0 ? 0 : random.nextInt(cs.length);
      for (int j = 0; j < cs.length; j++) {
        int c = cs[(start + j) % cs.length];
        if (seenCon[c] == stamp) {
          continue;
        }
        seenCon[c] = stamp;
        for (int u : conVars[c]) {
          if (seenVar[u] != stamp) {
            seenVar[u] = stamp;
            queue[tail++] = u;
          }
        }
      }
    }
    return relax;
  }

  /**
   * A term of the objective, chosen with a probability proportional to what it costs in the best
   * solution above its cheapest value at the root; -1 when no term costs anything. Measured from
   * the cheapest value, a request left unmet in a maximised sum costs its weight, which it would
   * not from 0 (team-assignment).
   */
  private int costlyTerm() {
    double total = 0;
    for (int k = 0; k < terms.length; k++) {
      total += excess(k);
    }
    if (total <= 0) {
      return terms.length == 0 ? -1 : terms[random.nextInt(terms.length)];
    }
    double r = random.nextDouble() * total;
    for (int k = 0; k < terms.length; k++) {
      r -= excess(k);
      if (r < 0) {
        return terms[k];
      }
    }
    return terms[terms.length - 1];
  }

  /** What term k costs in the best solution above its cheapest value at the root. */
  private double excess(int k) {
    double w = termWeights[k];
    return Math.max(0, w * termValues[k] - Math.min(w * termMin[k], w * termMax[k]));
  }

  /**
   * Propagation-guided neighbourhood: fixes batches of variables to their values in the best
   * solution and propagates, until at most the given number of variables is left free. Each batch
   * is a quarter of the variables still to fix, taken first among those whose domains the last
   * batch reduced most and then at random. A batch that fails is not fixed and ends the
   * neighbourhood.
   */
  private int[] propagationGuided(int relaxed) {
    int level = store.level;
    int[] order = freeOrder();
    int nextRandom = 0;
    int[] size = new int[vars.length];
    double[] reduction = new double[vars.length];
    boolean[] chosen = new boolean[vars.length];
    List<Integer> fixed = new ArrayList<>();
    Integer[] candidates = new Integer[vars.length];
    // batches that fail are halved; their variables stay free when a single one fails
    int maxBatch = Integer.MAX_VALUE;
    int failures = 0;
    store.setLevel(level + 1);
    try {
      int free = order.length;
      while (free > relaxed && failures < MAX_FAILURES) {
        for (int i = 0; i < vars.length; i++) {
          size[i] = vars[i].getSize();
        }
        int batch = Math.max(1, Math.min(maxBatch, (free - relaxed) / 4));
        int nc = 0;
        for (int i = 0; i < vars.length; i++) {
          if (reduction[i] > 0 && !vars[i].singleton() && !chosen[i]) {
            candidates[nc++] = i;
          }
        }
        Arrays.sort(candidates, 0, nc, (a, b) -> Double.compare(reduction[b], reduction[a]));
        List<Integer> step = new ArrayList<>(batch);
        for (int j = 0; j < nc && step.size() < batch; j++) {
          step.add(candidates[j]);
        }
        while (step.size() < batch && nextRandom < order.length) {
          int i = order[nextRandom++];
          if (!vars[i].singleton() && !chosen[i] && !step.contains(i)) {
            step.add(i);
          }
        }
        if (step.size() < batch) {
          // the random order is used up: start it again over the variables not chosen yet
          for (int i : order) {
            if (step.size() >= batch) {
              break;
            }
            if (!vars[i].singleton() && !chosen[i] && !step.contains(i)) {
              step.add(i);
            }
          }
        }
        if (step.isEmpty()) {
          break;
        }
        store.setLevel(store.level + 1);
        boolean consistent = true;
        try {
          for (int i : step) {
            if (vars[i].domain.contains(incumbent[i])) {
              vars[i].domain.inValue(store.level, vars[i], incumbent[i]);
            }
          }
          consistent = store.consistency();
        } catch (FailException _) {
          consistent = false;
        }
        if (!consistent) {
          // nogoods learned under the bound on the objective may exclude the best solution
          store.recentlyFailedConstraint = null;
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          failures++;
          if (step.size() == 1) {
            chosen[step.get(0)] = true;
          }
          maxBatch = Math.max(1, step.size() / 2);
          continue;
        }
        if (maxBatch < Integer.MAX_VALUE / 2) {
          maxBatch *= 2;
        }
        for (int i : step) {
          chosen[i] = true;
        }
        for (int i : step) {
          if (vars[i].singleton() && vars[i].value() == incumbent[i]) {
            fixed.add(i);
          }
        }
        free = 0;
        for (int i = 0; i < vars.length; i++) {
          if (!vars[i].singleton()) {
            free++;
            reduction[i] = size[i] > 0 ? 1.0 - (double) vars[i].getSize() / size[i] : 0;
          } else {
            reduction[i] = 0;
          }
        }
      }
    } finally {
      while (store.level > level) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
    int[] result = new int[fixed.size()];
    for (int j = 0; j < result.length; j++) {
      result[j] = fixed.get(j);
    }
    return result;
  }

  /** The variables outside the relaxed ones that can take their values in the best solution. */
  private int[] fixedOutside(boolean[] relax) {
    int[] fixed = new int[vars.length];
    int n = 0;
    for (int i = 0; i < vars.length; i++) {
      if (!relax[i] && !vars[i].singleton() && vars[i].domain.contains(incumbent[i])) {
        fixed[n++] = i;
      }
    }
    return Arrays.copyOf(fixed, n);
  }

  /**
   * Builds the graph of the variables and constraints of the store. Constraints with more than
   * {@link #MAX_ARITY} variables, and those on the objective, link too much to describe closeness,
   * so they are left out; the linear definition of the objective gives its terms.
   */
  private void buildGraph() {
    nodeOf = new IdentityHashMap<>();
    List<IntVar> nodeList = new ArrayList<>();
    for (IntVar x : vars) {
      nodeOf.put(x, nodeList.size());
      nodeList.add(x);
    }
    List<IntVar> others = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof IntVar x) {
        others.add(x);
      }
    }
    store.variablesHashMap.values().stream()
        .filter(BooleanVar.class::isInstance)
        .map(BooleanVar.class::cast)
        .sorted((a, b) -> a.id().compareTo(b.id()))
        .forEach(others::add);
    for (IntVar x : others) {
      if (!nodeOf.containsKey(x)) {
        nodeOf.put(x, nodeList.size());
        nodeList.add(x);
      }
    }
    nodes = nodeList.toArray(new IntVar[0]);
    Map<Constraint, Integer> conOf = new IdentityHashMap<>();
    List<int[]> conList = new ArrayList<>();
    List<List<Integer>> adjacency = new ArrayList<>();
    for (int i = 0; i < nodes.length; i++) {
      adjacency.add(new ArrayList<>());
    }
    List<int[]> taskList = new ArrayList<>();
    Map<Var, Boolean> taskStarts = new IdentityHashMap<>();
    List<int[][]> packingList = new ArrayList<>();
    List<int[]> lineList = new ArrayList<>();
    for (IntVar x : nodes) {
      for (Constraint c : x.constraintsWithWatches()) {
        if (conOf.containsKey(c)) {
          continue;
        }
        conOf.put(c, -1);
        if (c instanceof Alldistinct || c instanceof Alldifferent) {
          readLine(c, nodeOf, lineList);
        }
        readStructure(c, nodeOf, taskList, taskStarts);
        if (c instanceof Nooverlap packing) {
          readPacking(packing, nodeOf, packingList);
        }
        if (c instanceof Routes r) {
          imposedRoutes.add(r);
        } else if (c instanceof Circuit || c instanceof Subcircuit) {
          imposedCircuits.add(c);
        }
        if (cost != null && c.arguments().contains(cost)) {
          readObjective(c, nodeOf);
          continue;
        }
        if (c.arguments().size() > MAX_ARITY) {
          continue;
        }
        int[] members =
            c.arguments().stream()
                .map(nodeOf::get)
                .filter(java.util.Objects::nonNull)
                .mapToInt(Integer::intValue)
                .sorted()
                .toArray();
        if (members.length < 2) {
          continue;
        }
        int id = conList.size();
        conOf.put(c, id);
        conList.add(members);
        for (int v : members) {
          adjacency.get(v).add(id);
        }
      }
    }
    conVars = conList.toArray(new int[0][]);
    lines = lineList.toArray(new int[0][]);
    inLine = new boolean[nodes.length];
    for (int[] line : lines) {
      for (int u : line) {
        inLine[u] = true;
      }
    }
    tasks = taskList.toArray(new int[0][]);
    packings = packingList.toArray(new int[0][][]);
    nodeValue = new int[nodes.length];
    near = new int[nodes.length][];
    java.util.BitSet w = new java.util.BitSet(nodes.length);
    for (int[] t : tasks) {
      w.set(t[0]);
    }
    for (int[][] p : packings) {
      for (int[] r : p) {
        for (int u : r) {
          if (u >= 0) {
            w.set(u);
          }
        }
      }
    }
    watched = w.stream().toArray();
    varCons = new int[nodes.length][];
    for (int i = 0; i < nodes.length; i++) {
      varCons[i] = adjacency.get(i).stream().mapToInt(Integer::intValue).toArray();
    }
    seenVar = new int[nodes.length];
    seenCon = new int[conVars.length];
  }

  /** Records the scope of an all-different constraint of at least 3 decision variables. */
  private void readLine(Constraint c, Map<Var, Integer> nodeOf, List<int[]> lineList) {
    int[] members =
        c.arguments().stream()
            .map(nodeOf::get)
            .filter(u -> u != null && u < vars.length)
            .mapToInt(Integer::intValue)
            .distinct()
            .toArray();
    if (members.length >= 3) {
      lineList.add(members);
    }
  }

  /**
   * Relaxes the scopes of all-different constraints chosen at random, until enough decision
   * variables are relaxed, each with the decision variables that share a constraint of at most
   * {@link #LINE_ARITY} variables with a member and are in no all-different scope: on a round-robin
   * schedule with one all-different constraint over the opponents of each round, the opponents of
   * whole rounds with their venues and travels, so that rounds can be rematched and reordered.
   */
  private boolean[] linesRelax(int relaxed) {
    boolean[] relax = new boolean[vars.length];
    int[] order = shuffled(lines.length);
    int count = 0;
    for (int k = 0; k < order.length && count < relaxed; k++) {
      for (int u : lines[order[k]]) {
        if (!relax[u] && !vars[u].singleton()) {
          relax[u] = true;
          count++;
        }
        for (int c : varCons[u]) {
          if (conVars[c].length > LINE_ARITY) {
            continue;
          }
          for (int w : conVars[c]) {
            if (w < vars.length && !inLine[w] && !relax[w] && !vars[w].singleton()) {
              relax[w] = true;
              count++;
            }
          }
        }
      }
    }
    return relax;
  }

  /**
   * Records the tasks of a cumulative or unary resource (each start once, as nodes of its start,
   * duration and resource use, -1 for a constant).
   */
  private static void readStructure(
      Constraint c, Map<Var, Integer> nodeOf, List<int[]> taskList, Map<Var, Boolean> taskStarts) {
    if (c instanceof CumulativeBasic resource) {
      IntVar[][] t = resource.tasks();
      for (int i = 0; i < t[0].length; i++) {
        Integer start = nodeOf.get(t[0][i]);
        if (start == null || t[0][i].singleton() || taskStarts.put(t[0][i], true) != null) {
          continue;
        }
        taskList.add(new int[] {start, nodeOrNone(nodeOf, t[1][i]), nodeOrNone(nodeOf, t[2][i])});
      }
    }
  }

  /**
   * Records the rectangles of a non-overlap constraint as nodes, a constant as -1 - its value; a
   * constraint with a variable that is neither is left out.
   */
  private static void readPacking(
      Nooverlap c, Map<Var, Integer> nodeOf, List<int[][]> packingList) {
    IntVar[][] r = c.rectangles();
    int[][] rects = new int[r.length][4];
    for (int i = 0; i < r.length; i++) {
      for (int j = 0; j < 4; j++) {
        Integer node = r[i][j].singleton() ? null : nodeOf.get(r[i][j]);
        if (node != null) {
          rects[i][j] = node;
        } else if (r[i][j].singleton() && r[i][j].value() >= 0) {
          rects[i][j] = -1 - r[i][j].value();
        } else {
          return;
        }
      }
    }
    if (rects.length > 1) {
      packingList.add(rects);
    }
  }

  private static int nodeOrNone(Map<Var, Integer> nodeOf, IntVar x) {
    Integer node = x.singleton() ? null : nodeOf.get(x);
    return node == null ? -1 : node;
  }

  /**
   * Reads the terms of the objective from its linear definition {@code sum(w * t) + a * cost = c}:
   * cost = (c - sum(w * t)) / a, so a term costs -w / a times its value. The terms that are fixed
   * at the root cost the same in every solution and are left out.
   */
  private void readObjective(Constraint c, Map<Var, Integer> nodeOf) {
    if (terms.length > 0) {
      return;
    }
    LinearForm f = LinearForms.of(c);
    if (f == null || f.relation() != LinearForm.EQ) {
      return;
    }
    long a = 0;
    for (int i = 0; i < f.vars().length; i++) {
      if (f.vars()[i] == cost) {
        a += f.weights()[i];
      }
    }
    if (a == 0) {
      return;
    }
    List<Integer> ts = new ArrayList<>();
    List<Long> ws = new ArrayList<>();
    for (int i = 0; i < f.vars().length; i++) {
      IntVar t = f.vars()[i];
      Integer node = nodeOf.get(t);
      if (t == cost || t.singleton() || node == null) {
        continue;
      }
      ts.add(node);
      // the sign of -w / a; its size relative to other terms is what matters
      ws.add(a > 0 ? -f.weights()[i] : f.weights()[i]);
    }
    terms = ts.stream().mapToInt(Integer::intValue).toArray();
    termWeights = ws.stream().mapToLong(Long::longValue).toArray();
    termValues = new int[terms.length];
    termMin = new int[terms.length];
    termMax = new int[terms.length];
    for (int k = 0; k < terms.length; k++) {
      termMin[k] = nodes[terms[k]].min();
      termMax[k] = nodes[terms[k]].max();
    }
  }
}
