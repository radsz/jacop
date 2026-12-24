/*
 * Pruning.java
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

package org.jacop.constraints.netflow;

import static org.jacop.constraints.netflow.Assert.checkFlow;
import static org.jacop.constraints.netflow.Assert.checkStructure;
import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.ArrayList;
import java.util.List;
import java.util.PriorityQueue;
import org.jacop.constraints.netflow.DomainStructure.Behavior;
import org.jacop.constraints.netflow.simplex.Arc;
import org.jacop.constraints.netflow.simplex.Node;
import org.jacop.core.Domain;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.lcg.AtomicTrail;

/**
 * Network extension that performs domain pruning for network flow constraints.
 *
 * @author Robin Steiger and Radoslaw Szymanek
 * @version 5.0
 */
public class Pruning extends Network {

  // whether to count success rates, etc..
  private static final boolean DO_INSTRUMENTATION = false;

  // minimum number of pruned arcs of call
  private static final int MIN_NUM_PRUNING = 0;

  // percent of pruned arcs of call
  private static final double P_ATTEMPT_PRUNING = 1.0;

  // Increase in score upon successful pruning
  private static final int SUCCESS_SCORE = 5;

  // Decrease in score upon successful pruning
  private static final int FAIL_SCORE = 2;
  private final Statistics statistics;
  private final PriorityQueue<ArcCompanion> queue;
  private final PruningStrategy strategy;

  // whether residual arcs of any capacity are decided by shortest paths when they can be, not only
  // arcs of capacity one; setting the system property org.jacop.netflow.generalArcs to false probes
  // every such arc instead. It is read when the network is made, so that a test can compare the two
  private final boolean generalArcs =
      !"false".equals(System.getProperty("org.jacop.netflow.generalArcs"));

  // whether the arcs left after the shortest paths are probed by successive shortest paths instead
  // of pivots of the network simplex; setting the system property org.jacop.netflow.shortestPaths
  // to false keeps the pivots
  private final boolean shortestPaths =
      !"false".equals(System.getProperty("org.jacop.netflow.shortestPaths"));
  public int numActiveArcs;

  /** Shortest paths that decide residual arcs of capacity one without probing them. */
  private final ResidualDistances distances;

  /** The arc companions whose unit arcs the current pass decides by shortest paths. */
  private final List<ArcCompanion> companions = new ArrayList<>();

  /** Residual arcs of capacity one, grouped by the node their shortest path starts or ends at. */
  private final List<List<Arc>> unitArcs = new ArrayList<>();

  /** The number of the current pruning pass. */
  private int pass;

  /** The nodes whose distances a shortest path computation needs. */
  private Node[] targets = new Node[0];

  /**
   * Constructs a pruning network from the given nodes, arcs, and statistics tracker.
   *
   * @param nodes the list of nodes in the network.
   * @param arcs the list of arcs in the network.
   * @param statistics the statistics object for recording pruning instrumentation data.
   */
  public Pruning(List<Node> nodes, List<Arc> arcs, Statistics statistics) {

    super(nodes, arcs);

    this.queue = new PriorityQueue<>();
    this.strategy = new PercentStrategy(P_ATTEMPT_PRUNING, MIN_NUM_PRUNING);

    for (Arc arc : arcs) {
      if (arc.hasCompanion() && arc.index != DELETED_ARC) {
        queue.add(arc.getCompanion());
      }
    }
    this.numActiveArcs = queue.size();

    this.statistics = statistics;
    this.distances = new ResidualDistances(this.nodes);
    for (int i = 0; i < 2 * this.nodes.length; i++) {
      unitArcs.add(new ArrayList<>());
    }
  }

  private void xvarInMax(ArcCompanion companion, int maxFlow) {

    IntVar xVar = companion.xVar;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Xvars.arcsExamined++;
      sizeBefore = xVar.domain.getSize();
    }
    xVar.domain.inMax(store.level, xVar, maxFlow);
    if (DO_INSTRUMENTATION) {
      int sizeAfter = xVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Xvars.arcsPruned++;
        statistics.Xvars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  private void xvarInMin(ArcCompanion companion, int minFlow) {

    IntVar xVar = companion.xVar;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Xvars.arcsExamined++;
      sizeBefore = xVar.domain.getSize();
    }
    xVar.domain.inMin(store.level, xVar, minFlow);
    if (DO_INSTRUMENTATION) {
      int sizeAfter = xVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Xvars.arcsPruned++;
        statistics.Xvars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  private void nvarIn(ArcCompanion companion, int minFlow, int maxFlow) {
    IntVar nVar = companion.xVar;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Nvars.arcsExamined++;
      sizeBefore = nVar.domain.getSize();
    }
    nVar.domain.in(store.level, nVar, minFlow, maxFlow);
    if (DO_INSTRUMENTATION) {
      int sizeAfter = nVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Nvars.arcsPruned++;
        statistics.Nvars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  private void nvarInShift(ArcCompanion companion, IntDomain domain, int shift) {
    IntVar nVar = companion.xVar;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Nvars.arcsExamined++;
      sizeBefore = nVar.domain.getSize();
    }
    // under lazy clause generation a large variable takes only the bounds of a sparse shifted
    // domain: every value removed between them would be an atom
    AtomicTrail.inShift(store, nVar, domain, shift);
    if (DO_INSTRUMENTATION) {
      int sizeAfter = nVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Nvars.arcsPruned++;
        statistics.Nvars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  private void wvarIn(ArcCompanion companion, int maxCost) {
    IntVar wVar = companion.wVar;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Wvars.arcsExamined++;
      sizeBefore = wVar.domain.getSize();
    }
    wVar.domain.inMax(store.level, wVar, maxCost);

    if (DO_INSTRUMENTATION) {
      int sizeAfter = wVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Wvars.arcsPruned++;
        statistics.Wvars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  private void svarInDom(ArcCompanion companion, Domain domain) {
    svarPrune(companion, domain, true);
  }

  private void svarOutOfDom(ArcCompanion companion, IntDomain domain) {
    svarPrune(companion, domain, false);
  }

  private void svarPrune(ArcCompanion companion, Domain domain, boolean in) {
    IntVar sVar = companion.structure.variable;
    int sizeBefore;
    if (DO_INSTRUMENTATION) {
      statistics.Svars.arcsExamined++;
      sizeBefore = sVar.domain.getSize();
    }
    // under lazy clause generation a large variable takes only the bounds of the values of its
    // arcs: every value removed between them would be an atom
    if (in) {
      AtomicTrail.in(store, sVar, (IntDomain) domain);
    } else {
      AtomicTrail.inComplement(store, sVar, (IntDomain) domain);
    }
    if (DO_INSTRUMENTATION) {
      int sizeAfter = sVar.domain.getSize();
      if (sizeAfter < sizeBefore) {
        statistics.Svars.arcsPruned++;
        statistics.Svars.amountPruned += sizeBefore - sizeAfter;
        companion.pruningScore += SUCCESS_SCORE;
      } else {
        companion.pruningScore -= FAIL_SCORE;
      }
    }
  }

  void pruneNodesWithSmallDegree() {
    // Repeat until nothing changes, as a value removed at one node can be removed further along a
    // path of nodes with two arcs; the store does not wake this constraint for its own pruning.
    boolean pruned = store.propagationHasOccurred;
    do {
      store.propagationHasOccurred = false;
      for (Node node : nodes) {
        if (node.degree == 1) {
          pruneDegree1Node(node);
        } else if (node.degree == 2) {
          pruneDegree2Node(node);
        }
      }
      pruned |= store.propagationHasOccurred;
    } while (store.propagationHasOccurred);
    store.propagationHasOccurred = pruned;
  }

  private void pruneDegree1Node(Node node) {
    Arc arc = node.adjacencyList[0];
    ArcCompanion companion = arc.companion;
    if (companion == null || companion.xVar == null) {
      return;
    }
    int flow = companion.flowOffset + arc.sister.capacity;
    if (arc.head == node) {
      if (ASSERTS_ENABLED && arc.sister.capacity != -node.balance) {
        throw new IllegalStateException(String.valueOf("\n" + node + "\n" + arc));
      }
    } else {
      if (ASSERTS_ENABLED && arc.sister.capacity != node.balance) {
        throw new IllegalStateException(String.valueOf("\n" + node + "\n" + arc));
      }
    }
    nvarIn(companion, flow, flow);
  }

  private void pruneDegree2Node(Node node) {
    Arc arc1 = node.adjacencyList[0];
    Arc arc2 = node.adjacencyList[1];
    ArcCompanion companion1 = arc1.companion;
    ArcCompanion companion2 = arc2.companion;
    if (companion1 == null
        || companion1.xVar == null
        || companion2 == null
        || companion2.xVar == null) {
      return;
    }

    boolean differentDir;
    int shift = -companion1.flowOffset;
    if (arc1.head == node) {
      differentDir = arc2.head != node;
      shift += node.balance;
    } else {
      differentDir = arc2.head == node;
      shift -= node.balance;
    }
    if (differentDir) {
      shift += companion2.flowOffset;
    } else {
      shift -= companion2.flowOffset;
    }

    IntVar xvar1 = companion1.xVar;
    IntVar xvar2 = companion2.xVar;
    if (differentDir) {
      nvarInShift(companion1, xvar2.domain, -shift);
      nvarInShift(companion2, xvar1.domain, shift);
    } else {
      pruneDegree2NodeSameDir(companion1, companion2, xvar1, xvar2, shift);
    }
  }

  private void pruneDegree2NodeSameDir(
      ArcCompanion companion1, ArcCompanion companion2, IntVar xvar1, IntVar xvar2, int shift) {
    IntDomain xDom = xvar1.dom();
    IntervalDomain yDomIn = new IntervalDomain(xDom.noIntervals() + 1);
    for (int i = xDom.noIntervals() - 1; i >= 0; i--) {
      yDomIn.unionAdapt(new Interval(-shift - xDom.rightElement(i), -shift - xDom.leftElement(i)));
    }
    nvarInShift(companion2, yDomIn, 0);

    IntDomain yDom = xvar2.domain;
    IntervalDomain xDomIn = new IntervalDomain(yDom.noIntervals() + 1);
    for (int i = yDom.noIntervals() - 1; i >= 0; i--) {
      xDomIn.unionAdapt(new Interval(-shift - yDom.rightElement(i), -shift - yDom.leftElement(i)));
    }
    nvarInShift(companion1, xDomIn, 0);
  }

  /**
   * Analyzes arcs in the network to perform domain pruning based on sensitivity analysis.
   *
   * @param costLimit the maximum cost increase allowed for pruning decisions.
   */
  public void analyze(long costLimit) {

    pass++;
    analyzeUnitArcs(costLimit);

    ArcCompanion prev = null;
    strategy.init();
    ArcCompanion companion = strategy.next();

    if (DO_INSTRUMENTATION && companion != null) {
      recordInstrumentationMax(companion);
    }

    while (companion != null) {
      analyzeCompanionArcs(companion, costLimit);

      if (companion.wVar != null && companion.flowOffset > 0) {
        int maxCost =
            (int)
                Math.min(
                    Integer.MAX_VALUE, companion.wVar.min() + costLimit / companion.flowOffset);
        wvarIn(companion, maxCost);
      }

      prev = companion;
      companion = strategy.next();
    }
    if (DO_INSTRUMENTATION && prev != null) {
      recordInstrumentationMin(prev);
    }
    strategy.close();
  }

  /**
   * Decides every residual arc of capacity one whose sister has no residual capacity, such as the
   * arcs of a variable to its values. One unit of flow fits through such an arc (u, v) within the
   * cost limit exactly when its reduced cost plus the shortest residual path from v back to u is at
   * most the limit; this is the result the probe of analyzeArc computes, without pivots. Pruning an
   * arc only removes residual arcs, so distances computed before it never exceed the current ones
   * and an arc found too expensive stays too expensive.
   *
   * @param costLimit the maximum cost increase allowed
   */
  private void analyzeUnitArcs(long costLimit) {
    // a failure in an earlier pass can leave arcs behind
    for (List<Arc> arcs : unitArcs) {
      arcs.clear();
    }
    // all active arcs, read without polling the queue, so that the strategy picks the arcs to
    // probe in its own order; deciding an arc the strategy does not pick only prunes more
    companions.clear();
    for (ArcCompanion companion : queue) {
      if (companion.arc.index != DELETED_ARC) {
        companions.add(companion);
      }
    }
    int[] origins = new int[2 * nodes.length];
    for (ArcCompanion companion : companions) {
      for (Arc arc : new Arc[] {companion.arc, companion.arc.sister}) {
        if (isUnitArc(arc)) {
          origins[2 * arc.head.index]++;
          origins[2 * arc.tail().index + 1]++;
        }
      }
    }
    // a path from v to u is computed from v, or backwards from u, whichever serves more arcs
    for (ArcCompanion companion : companions) {
      for (Arc arc : new Arc[] {companion.arc, companion.arc.sister}) {
        if (isUnitArc(arc)) {
          int fromHead = 2 * arc.head.index;
          int toTail = 2 * arc.tail().index + 1;
          unitArcs.get(origins[fromHead] >= origins[toTail] ? fromHead : toTail).add(arc);
        }
      }
    }
    for (int key = 0; key < unitArcs.size(); key++) {
      List<Arc> arcs = unitArcs.get(key);
      if (arcs.isEmpty()) {
        continue;
      }
      boolean reverse = (key & 1) == 1;
      long minimumReducedCost = Long.MAX_VALUE;
      for (Arc arc : arcs) {
        minimumReducedCost = Math.min(minimumReducedCost, arc.reducedCost());
      }
      if (ASSERTS_ENABLED && minimumReducedCost < 0) {
        throw new IllegalStateException(
            "Negative reduced cost "
                + arcs
                + " opt="
                + org.jacop.constraints.netflow.Assert.checkOptimality(this)
                + " key="
                + key);
      }
      if (targets.length < arcs.size()) {
        targets = new Node[2 * arcs.size()];
      }
      for (int i = 0; i < arcs.size(); i++) {
        targets[i] = reverse ? arcs.get(i).head : arcs.get(i).tail();
      }
      distances.compute(
          nodes[key >> 1], reverse, costLimit - minimumReducedCost, targets, arcs.size());
      for (Arc arc : arcs) {
        decide(arc, reverse ? arc.head : arc.tail(), costLimit);
      }
      arcs.clear();
    }
  }

  private boolean isUnitArc(Arc arc) {
    return arc.capacity > 0
        && arc.decidedPass != pass
        && (generalArcs || arc.capacity == 1 && arc.sister.capacity == 0);
  }

  /**
   * Decides a residual arc (u, v) from the shortest residual path from v back to u, whose end the
   * last distance computation reached as the given node, when that path gives the exact answer of
   * the probe of analyzeArc. Pushing flow around the cycle of the arc and a path costs, per unit,
   * the reduced cost of the arc plus the length of the path, and the successive shortest paths of a
   * minimum cost flow cost no less per unit as more flow is pushed (Ahuja, Magnanti and Orlin,
   * Network Flows, 1993, ch. 9). So the shortest cycle of length L bounds the flow the arc can take
   * within the cost limit by limit / L, and when that flow (or all the residual capacity, for L =
   * 0) fits along the shortest path itself, it is exactly what the probe finds. An arc that no path
   * reaches within the limit takes no flow. Other arcs, and paths that go back through the arc
   * itself, are left to the probe.
   *
   * @param arc the residual arc
   * @param end the node at which a path from the head of the arc reaches its tail
   * @param costLimit the maximum cost increase allowed
   */
  private void decide(Arc arc, Node end, long costLimit) {
    long distance = distances.distance(end);
    if (distance == ResidualDistances.UNREACHED || arc.reducedCost() + distance > costLimit) {
      // no unit of flow fits through the arc
      arc.decidedPass = pass;
      pruneArc(arc.capacity, arc.sister.capacity, arc.forward, arc.getCompanion());
      return;
    }
    if (arc.capacity == 1 && arc.sister.capacity == 0) {
      // the one unit fits
      arc.decidedPass = pass;
      return;
    }
    long unitCost = arc.reducedCost() + distance;
    int fits = unitCost == 0 ? arc.capacity : (int) Math.min(arc.capacity, costLimit / unitCost);
    if (fits > distances.room(end, arc)) {
      return;
    }
    arc.decidedPass = pass;
    if (fits < arc.capacity) {
      pruneArc(arc.capacity - fits, arc.sister.capacity + fits, arc.forward, arc.getCompanion());
    }
  }

  private void recordInstrumentationMax(ArcCompanion companion) {
    statistics.Xvars.maxScoreSum += companion.pruningScore;
    statistics.Wvars.maxScoreSum += companion.pruningScore;
    statistics.Svars.maxScoreSum += companion.pruningScore;
  }

  private void recordInstrumentationMin(ArcCompanion prev) {
    statistics.Xvars.minScoreSum += prev.pruningScore;
    statistics.Wvars.minScoreSum += prev.pruningScore;
    statistics.Svars.minScoreSum += prev.pruningScore;
  }

  private void analyzeCompanionArcs(ArcCompanion companion, long costLimit) {
    Arc arc1 = companion.arc;
    Arc arc2 = arc1.sister;
    int residual1 = arc1.capacity;
    int residual2 = arc2.capacity;

    if (residual1 == 0) {
      analyzeArcHelper(arc2, costLimit);
    } else if (residual2 == 0) {
      analyzeArcHelper(arc1, costLimit);
    } else if (residual1 < residual2) {
      analyzeArcHelper(arc1, costLimit);
      analyzeArcHelper(arc2, costLimit);
    } else {
      analyzeArcHelper(arc2, costLimit);
      analyzeArcHelper(arc1, costLimit);
    }
  }

  private void analyzeArcHelper(Arc arc, long costLimit) {
    if (arc.capacity == 0 || arc.decidedPass == pass) {
      return;
    }

    if (shortestPaths) {
      int fits =
          distances.fits(arc.head, arc.tail(), arc, arc.capacity, arc.reducedCost(), costLimit);
      if (fits >= 0) {
        arc.decidedPass = pass;
        if (fits < arc.capacity) {
          pruneArc(
              arc.capacity - fits, arc.sister.capacity + fits, arc.forward, arc.getCompanion());
        }
        return;
      }
    }

    int capacity = arc.capacity;
    int flow = analyzeArc(arc, costLimit);
    if (ASSERTS_ENABLED && arc.capacity != capacity - flow) {
      throw new IllegalStateException("Assertion failed");
    }

    final int _capacity = arc.capacity;
    final int _residual = arc.sister.capacity;
    final boolean _forward = arc.forward;
    final ArcCompanion _companion = arc.getCompanion();

    if (arc.index == DELETED_ARC) {
      addArcWithFlow(arc);
    }
    if (ASSERTS_ENABLED && !checkFlow(this)) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && !checkStructure(this)) {
      throw new IllegalStateException("Assertion failed");
    }

    if (DO_INSTRUMENTATION) {
      if (_companion.xVar != null) {
        statistics.Xvars.arcsExamined++;
      }
      if (_companion.wVar != null) {
        statistics.Wvars.arcsExamined++;
      }
      if (_companion.structure != null) {
        statistics.Svars.arcsExamined++;
      }
    }

    if (_capacity > 0) {
      pruneArc(_capacity, _residual, _forward, _companion);
    }

    // restore optimal flow
    reoptimize(999999);
  }

  private int analyzeArc(Arc arc, long costLimit) {
    if (ASSERTS_ENABLED && arc.capacity <= 0) {
      throw new IllegalStateException("Assertion failed");
    }

    // Remove arc from graph
    if (arc.index == TREE_ARC && !dualPivot(arc.sister)) {
      // This is the last arc in the cut, prune all remaining capacity
      return 0;
    }
    removeArc(arc);

    // perform sensitivity analysis
    int flow = 0;
    int capacity = arc.capacity;
    Node source = arc.head;
    Node sink = arc.tail();

    long[] state = new long[] {flow, capacity, costLimit};
    analyzeArcLoop(arc, source, sink, state);
    flow = (int) state[0];

    IntVar wVar = arc.getCompanion().wVar;

    if (arc.cost != -arc.sister.cost) {
      throw new AssertionError();
    }
    if (wVar != null) {
      if (arc.forward && wVar.min() != arc.cost) {
        throw new AssertionError();
      }
      if (!arc.forward && wVar.min() != -arc.cost) {
        throw new AssertionError();
      }
    }

    arc.addFlow(flow);

    return flow;
  }

  private void analyzeArcLoop(Arc arc, Node source, Node sink, long[] state) {
    while (state[1] > 0) {
      long unitCost = arc.reducedCost();
      if (ASSERTS_ENABLED && unitCost < 0) {
        throw new IllegalStateException("Assertion failed");
      }
      if (unitCost > 0) {
        long maxCapacity = state[2] / unitCost;
        if (state[1] > maxCapacity) {
          state[1] = maxCapacity;
          if (state[1] == 0) {
            break;
          }
        }
      }
      int delta = augmentFlow(source, sink, (int) state[1]);
      state[0] += delta;
      state[1] -= delta;
      state[2] -= unitCost * delta;
      if (state[1] == 0 || !dualPivot(blocking)) {
        break;
      }
    }
  }

  private void pruneArcForward(int residual, ArcCompanion companion) {
    if (companion.xVar != null) {
      int maxFlow = companion.flowOffset + residual;
      xvarInMax(companion, maxFlow);
      companion.changeMaxCapacity(maxFlow);
      modified(companion);
    }
    DomainStructure structure = companion.structure;
    if (companion.structure != null && !structure.isGrounded(companion.arcId)) {
      int arcId = companion.arcId;
      if (structure.behavior != Behavior.PRUNE_INACTIVE) {
        // the complement ends at MIN_INT..MAX_INT, and the variable may hold values beyond it
        svarOutOfDom(companion, structure.domains[arcId]);
      }
    }
  }

  private void pruneArcBackward(int capacity, ArcCompanion companion) {
    if (companion.xVar != null) {
      int minFlow = companion.flowOffset + capacity;
      xvarInMin(companion, minFlow);
      companion.changeMinCapacity(minFlow);
      modified(companion);
    }
    DomainStructure structure = companion.structure;
    if (companion.structure != null && !structure.isGrounded(companion.arcId)) {
      int arcId = companion.arcId;
      if (structure.behavior != Behavior.PRUNE_ACTIVE) {
        Domain arcDomain = structure.domains[arcId];
        svarInDom(companion, arcDomain);
      }
    }
  }

  private void pruneArc(int capacity, int residual, boolean forward, ArcCompanion companion) {
    if (ASSERTS_ENABLED && capacity <= 0) {
      throw new IllegalStateException("Assertion failed");
    }

    if (forward) {
      pruneArcForward(residual, companion);
    } else {
      pruneArcBackward(capacity, companion);
    }
  }

  interface PruningStrategy {

    void init();

    ArcCompanion next();

    void close();
  }

  /** Percentage-based pruning strategy. */
  public class PercentStrategy implements PruningStrategy {

    final double percentage;
    final int minimum;
    final List<ArcCompanion> seen = new ArrayList<>();
    int i;
    int limit;

    PercentStrategy(double percentage, int minimum) {
      this.percentage = percentage;
      this.minimum = minimum;
    }

    /** Initializes the strategy by counting active arcs and computing the pruning limit. */
    @Override
    public void init() {
      int numActiveArcs = 0;
      for (ArcCompanion c : queue) {
        if (c.arc.index != DELETED_ARC) {
          numActiveArcs++;
        }
      }

      i = 0;
      limit =
          Math.max(Math.min(minimum, numActiveArcs), (int) Math.round(numActiveArcs * percentage));
    }

    /**
     * Returns the next arc companion to be pruned, or null if the limit has been reached.
     *
     * @return the next arc companion, or null if no more arcs should be examined.
     */
    @Override
    public ArcCompanion next() {
      if (i < limit) {
        ArcCompanion companion = queue.poll();
        seen.add(companion);
        if (companion.arc.index == DELETED_ARC) {
          return next();
        }
        i++;
        return companion;
      }
      return null;
    }

    /** Restores all examined arc companions back into the priority queue. */
    @Override
    public void close() {
      queue.addAll(seen);
      seen.clear();
    }
  }
}
