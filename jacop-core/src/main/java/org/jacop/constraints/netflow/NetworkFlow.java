/*
 * NetworkFlow.java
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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.RemoveLevelLate;
import org.jacop.api.Stateful;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.netflow.simplex.Arc;
import org.jacop.constraints.netflow.simplex.Node;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * The network flow constraint. Use the NetworkBuilder to create a network and instantiate the
 * network.
 *
 * @author Robin Steiger and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class NetworkFlow extends Constraint
    implements UsesQueueVariable, Stateful, RemoveLevelLate, Copyable<NetworkFlow>, Explainable {

  /** Instance counter. */
  static final AtomicInteger idNumber = new AtomicInteger(0);

  private static final int QUEUE_INDEX = 2;
  private static final boolean DO_INSTRUMENTATION = false;
  private static final boolean SHOW_LEVEL = false;

  /** The network. */
  private final Pruning network;

  /** The variables and their handlers. */
  private final Map<IntVar, VarHandler> map;

  /** The set of queued variables. */
  private final Set<IntVar> queue;

  /** The lowest level of the queued changes. */
  private int queuedLevel = Integer.MAX_VALUE;

  final Statistics statistics = new Statistics();

  /** The cost variable. */
  private IntVar costVariable;

  /** Disables the queue variable function during consistency. */
  private boolean disableQueueVariable;

  /**
   * The store level at which the constraint was imposed. Removing that level removes the constraint
   * and empties the timestamps made by impose, so the levels removed from then on are ignored until
   * the constraint is imposed again.
   */
  private int imposedAt;

  /** Pairs of a variable of the caller and the copy the network uses for one of its roles. */
  private final List<IntVar[]> copies = new ArrayList<>();

  /** The network as given to the constructor, or null if it has handlers a copy cannot rebuild. */
  private final Definition definition;

  /**
   * While the constructor separates the roles of variables: the copies to use, by variable, for a
   * copy of a network that already has them; null otherwise.
   */
  private Map<IntVar, ArrayDeque<IntVar>> presetCopies;

  /**
   * The network as built, before any propagation changes the nodes and arcs: nodes by name and
   * balance, arcs by the positions of their nodes, cost, capacities and variables, and the handlers
   * by the positions of their arcs. A class rather than a record, since it holds arrays.
   */
  private static final class Definition {
    private final String[] names;
    private final int[] balances;
    private final int[][] arcs;
    private final IntVar[] flows;
    private final IntVar[] weights;
    private final Object[] handlers;
    private final IntVar costVariable;

    private Definition(
        String[] names,
        int[] balances,
        int[][] arcs,
        IntVar[] flows,
        IntVar[] weights,
        Object[] handlers,
        IntVar costVariable) {
      this.names = names;
      this.balances = balances;
      this.arcs = arcs;
      this.flows = flows;
      this.weights = weights;
      this.handlers = handlers;
      this.costVariable = costVariable;
    }

    /** A handler of the variable of a domain structure. */
    private static final class Structure {
      private final IntVar variable;
      private final IntDomain[] domains;
      private final int[] arcs;
      private final DomainStructure.Behavior behavior;

      private Structure(
          IntVar variable, IntDomain[] domains, int[] arcs, DomainStructure.Behavior behavior) {
        this.variable = variable;
        this.domains = domains;
        this.arcs = arcs;
        this.behavior = behavior;
      }
    }

    static Definition of(
        List<Node> nodes, List<Arc> arcs, List<VarHandler> handlers, IntVar costVariable) {
      Map<Node, Integer> nodeIndex = new IdentityHashMap<>();
      String[] names = new String[nodes.size()];
      int[] balances = new int[nodes.size()];
      for (int i = 0; i < names.length; i++) {
        Node node = nodes.get(i);
        nodeIndex.put(node, i);
        names[i] = node.name;
        balances[i] = node.initialBalance;
      }
      Map<Arc, Integer> arcIndex = new IdentityHashMap<>();
      int[][] arcData = new int[arcs.size()][];
      IntVar[] flows = new IntVar[arcs.size()];
      IntVar[] weights = new IntVar[arcs.size()];
      for (int i = 0; i < arcData.length; i++) {
        Arc arc = arcs.get(i);
        Integer tail = nodeIndex.get(arc.tail());
        Integer head = nodeIndex.get(arc.head);
        if (tail == null || head == null || !arc.forward) {
          return null;
        }
        arcIndex.put(arc, i);
        int lower = arc.companion == null ? 0 : arc.companion.flowOffset;
        arcData[i] = new int[] {tail, head, arc.cost, lower, lower + arc.capacity};
        if (arc.companion != null) {
          flows[i] = arc.companion.xVar;
          weights[i] = arc.companion.wVar;
        }
      }
      Object[] handlerData = new Object[handlers.size()];
      for (int i = 0; i < handlerData.length; i++) {
        VarHandler handler = handlers.get(i);
        if (handler instanceof ArcCompanion companion && arcIndex.containsKey(companion.arc)) {
          handlerData[i] = arcIndex.get(companion.arc);
        } else if (handler instanceof DomainStructure structure
            && structure.getClass() == DomainStructure.class) {
          int[] structureArcs = new int[structure.arcs.length];
          for (int k = 0; k < structureArcs.length; k++) {
            Integer index = arcIndex.get(structure.arcs[k]);
            if (index == null) {
              return null;
            }
            structureArcs[k] = index;
          }
          handlerData[i] =
              new Structure(
                  structure.variable, structure.domains.clone(), structureArcs, structure.behavior);
        } else {
          return null;
        }
      }
      return new Definition(names, balances, arcData, flows, weights, handlerData, costVariable);
    }

    NetworkBuilder build(VarMap map) {
      NetworkBuilder builder =
          new NetworkBuilder(costVariable == null ? null : map.get(costVariable));
      Node[] nodes = new Node[names.length];
      for (int i = 0; i < nodes.length; i++) {
        nodes[i] = builder.addNode(names[i], balances[i]);
      }
      Arc[] built = new Arc[arcs.length];
      for (int i = 0; i < built.length; i++) {
        int[] a = arcs[i];
        IntVar weight = weights[i] == null ? null : map.get(weights[i]);
        // the cost of an arc with a weight variable is the variable's minimum, as in the builder
        int cost = weight == null ? a[2] : weight.min();
        built[i] = new Arc(nodes[a[0]], nodes[a[1]], cost, a[3], a[4]);
        builder.arcList.add(built[i]);
        if (flows[i] != null || weights[i] != null) {
          if (built[i].companion == null) {
            built[i].companion = new ArcCompanion(built[i], 0);
          }
          built[i].companion.xVar = flows[i] == null ? null : map.get(flows[i]);
          built[i].companion.wVar = weight;
        }
      }
      for (Object handler : handlers) {
        if (handler instanceof Structure st) {
          Arc[] structureArcs = new Arc[st.arcs.length];
          for (int k = 0; k < structureArcs.length; k++) {
            structureArcs[k] = built[st.arcs[k]];
          }
          // a domain structure reorders its domains as it grounds arcs: each copy gets its own
          builder.handlerList.add(
              new DomainStructure(
                  map.get(st.variable), st.domains.clone(), structureArcs, st.behavior));
        } else {
          builder.handlerList.add(built[(Integer) handler].companion);
        }
      }
      return builder;
    }
  }

  /**
   * Tells whether the balances the network simplex keeps at the nodes stay within int: at every
   * node the absolute balance plus, over the arcs at the node with a lower capacity or a variable,
   * the largest absolute flow is at most Integer.MAX_VALUE. A node's balance starts as its own
   * balance less the lower capacities of its arcs and moves with their flows, so five arcs of flow
   * -5e8 or 5e8 out of a node of balance 5e8 overflowed it and lost every solution.
   *
   * @param nodes the nodes of the network.
   * @param arcs the arcs of the network, as built (before any flow is computed).
   * @return true when the balances fit in int.
   */
  public static boolean balancesFitInt(List<Node> nodes, List<Arc> arcs) {
    Map<Node, Long> bound = new IdentityHashMap<>();
    for (Node node : nodes) {
      bound.put(node, Math.abs((long) node.initialBalance));
    }
    for (Arc arc : arcs) {
      if (arc.companion == null) {
        continue;
      }
      long lower = arc.companion.flowOffset;
      long upper = lower + arc.capacity + arc.sister.capacity;
      long flow = Math.max(Math.abs(lower), Math.abs(upper));
      bound.merge(arc.tail(), flow, Long::sum);
      bound.merge(arc.head, flow, Long::sum);
    }
    return bound.values().stream().allMatch(b -> b <= Integer.MAX_VALUE);
  }

  /* Initialization */

  // It can handle duplicates of variables thanks to using MultiVarHandler that takes care of this.
  private NetworkFlow(
      List<Node> nodes,
      List<Arc> arcs,
      List<VarHandler> flowVariables,
      IntVar cost,
      Map<IntVar, ArrayDeque<IntVar>> presetCopies) {

    if (!balancesFitInt(nodes, arcs)) {
      throw new IllegalArgumentException(
          "NetworkFlow: the flows at a node may sum beyond Integer.MAX_VALUE");
    }
    // the network of the caller, before separateRoles gives variables in two roles a copy
    this.definition = Definition.of(nodes, arcs, flowVariables, cost);
    this.network = new Pruning(nodes, arcs, statistics);
    this.map = Var.createEmptyPositioning();
    this.queue = new LinkedHashSet<>();
    this.costVariable = cost;
    this.presetCopies = presetCopies;
    // may replace costVariable by a copy
    separateRoles(flowVariables);
    this.presetCopies = null;

    for (VarHandler ds : flowVariables) {
      for (IntVar v : ds.listVariables()) {
        VarHandler handler = map.get(v);
        if (handler == null) {
          map.put(v, ds);
        } else if (handler instanceof MultiVarHandler varHandler) {
          varHandler.add(ds);
        } else {
          map.put(v, new MultiVarHandler(v, handler, ds));
        }
      }
    }

    // the cost variable is in the scope, so a network built without one gets it here
    if (this.costVariable == null) {
      if (map.isEmpty()) {
        throw new IllegalArgumentException("NetworkFlow needs a cost variable or a variable");
      }
      this.costVariable = new IntVar(map.keySet().iterator().next().getStore(), 0, 0);
      log.error("WARNING: No cost variable was set, using zero cost.");
    }
    IntVar localCostVariable = this.costVariable;

    map.put(
        localCostVariable,
        new VarHandler() {
          @Override
          public List<IntVar> listVariables() {
            return Collections.singletonList(localCostVariable);
          }

          @Override
          public int getPruningEvent(Var variable) {
            return IntDomain.ANY;
          }

          @Override
          public void processEvent(IntVar variable, MutableNetwork network) {
            // the cost variable needs no handling of its events here
          }
        });

    // fields in superclass
    this.queueIndex = QUEUE_INDEX;
    this.numberId = idNumber.incrementAndGet();

    setScope(Stream.concat(map.keySet().stream(), Stream.of(localCostVariable)));
  }

  /**
   * A variable that is the weight of an arc and also the flow or structure variable of another arc,
   * or the cost and also an arc variable, is pruned in one role during the sensitivity analysis
   * while the network still holds its old bounds in the other role (an arc cost no longer equal to
   * its weight's minimum, or a cost bound computed from stale flows). Such a weight and such a cost
   * get a copy of their own, kept equal to the original by an XeqY imposed with the network, and so
   * does the flow variable of an arc that is also the variable of a domain structure.
   */
  private void separateRoles(List<VarHandler> handlers) {
    // a flow variable that is also a structure variable lost solutions
    Set<IntVar> structureVariables = Collections.newSetFromMap(new IdentityHashMap<>());
    for (VarHandler handler : handlers) {
      if (!(handler instanceof ArcCompanion)) {
        structureVariables.addAll(handler.listVariables());
      }
    }
    for (VarHandler handler : handlers) {
      if (handler instanceof ArcCompanion companion
          && companion.xVar != null
          && !companion.xVar.singleton()
          && structureVariables.contains(companion.xVar)) {
        companion.xVar = copyOf(companion.xVar);
      }
    }
    Set<IntVar> arcVariables = Collections.newSetFromMap(new IdentityHashMap<>());
    for (VarHandler handler : handlers) {
      if (handler instanceof ArcCompanion companion) {
        if (companion.xVar != null) {
          arcVariables.add(companion.xVar);
        }
      } else {
        arcVariables.addAll(handler.listVariables());
      }
    }
    for (VarHandler handler : handlers) {
      if (handler instanceof ArcCompanion companion
          && companion.wVar != null
          && !companion.wVar.singleton()
          && (arcVariables.contains(companion.wVar) || companion.wVar == costVariable)) {
        companion.wVar = copyOf(companion.wVar);
      }
    }
    for (VarHandler handler : handlers) {
      arcVariables.addAll(handler.listVariables());
    }
    if (costVariable != null && arcVariables.contains(costVariable)) {
      costVariable = copyOf(costVariable);
    }
  }

  private IntVar copyOf(IntVar variable) {
    ArrayDeque<IntVar> preset = presetCopies == null ? null : presetCopies.get(variable);
    IntVar copy =
        preset != null && !preset.isEmpty()
            ? preset.poll()
            : new IntVar(variable.getStore(), variable.dom().cloneLight());
    copies.add(new IntVar[] {variable, copy});
    return copy;
  }

  /**
   * It constructs a network flow constraint from a network builder.
   *
   * @param builder the network builder containing nodes, arcs, handlers, and cost variable.
   */
  public NetworkFlow(NetworkBuilder builder) {

    this(builder.nodeList, builder.arcList, builder.handlerList, builder.costVariable, null);
  }

  /** The explanations for lazy clause generation, built on first use; null when there are none. */
  private NetworkFlowExplanation explanation;

  private boolean explanationBuilt;

  private NetworkFlowExplanation explanation(AtomicTrail trail) {
    if (!explanationBuilt) {
      explanationBuilt = true;
      if (definition != null && copies.isEmpty()) {
        boolean structures = false;
        for (Object handler : definition.handlers) {
          structures |= !(handler instanceof Integer);
        }
        explanation =
            NetworkFlowExplanation.of(
                trail,
                definition.balances,
                definition.arcs,
                definition.flows,
                definition.weights,
                structures,
                costVariable);
      }
    }
    return explanation;
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    NetworkFlowExplanation e = explanation(trail);
    return e != null && e.explain(trail, entry, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    NetworkFlowExplanation e = explanation(trail);
    return e != null && e.explainFailure(trail, out);
  }

  // the variable a map gives v, or null when the map has none
  private static IntVar mappedOrNull(VarMap map, IntVar v) {
    try {
      return map.get(v);
    } catch (IllegalArgumentException _) {
      return null;
    }
  }

  @Override
  public NetworkFlow copy(VarMap map) {
    if (definition == null) {
      throw new UnsupportedOperationException("This network has handlers a copy cannot rebuild");
    }
    // a variable in two roles gets the copy of the variable this network gave it, when the map
    // has one: the explanations name that variable, so a copy with a fresh one left the atoms on
    // it unconstrained (the explanation checker then reported a correct reason as wrong)
    Map<IntVar, ArrayDeque<IntVar>> preset = new IdentityHashMap<>();
    for (IntVar[] pair : copies) {
      IntVar original = mappedOrNull(map, pair[0]);
      IntVar copy = mappedOrNull(map, pair[1]);
      // an unmapped copy, or a map that merged the roles: a fresh copy keeps them apart
      if (copy != null && original != null && copy != original) {
        preset.computeIfAbsent(original, k -> new ArrayDeque<>()).add(copy);
      }
    }
    NetworkBuilder builder = definition.build(map);
    return new NetworkFlow(
        builder.nodeList, builder.arcList, builder.handlerList, builder.costVariable, preset);
  }

  @Override
  public boolean canCopy() {
    return definition != null;
  }

  @Override
  public int getConsistencyPruningEvent(Var v) {
    return map.get(v).getPruningEvent(v);
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    throw new IllegalStateException("Not yet implemented as more precise variant exists.");
  }

  @Override
  public void impose(Store store) {

    network.initialize(store);
    network.restoreAll();

    // register with store
    queueIndex = QUEUE_INDEX;
    store.registerRemoveLevelLateListener(this);
    imposedAt = store.level;
    super.impose(store);

    for (IntVar[] pair : copies) {
      store.impose(new XeqY(pair[0], pair[1]));
    }
  }

  /* Search {@literal &} Backtracking */
  @Override
  public void queueVariable(int level, Var variable) {

    if (!disableQueueVariable) {
      if (variable == costVariable) {
        return;
      }
      queue.add((IntVar) variable);
      queuedLevel = Math.min(queuedLevel, level);
    }
  }

  /**
   * Updates the network graph with queued variable changes.
   *
   * @return true if any variable change was processed.
   */
  private boolean updateGraph() {
    boolean changed = !queue.isEmpty();
    // update graph
    network.increaseLevel();
    try {
      disableQueueVariable = true;
      // a level at or below the imposition is never removed while the constraint is there; the
      // variables queued by the imposition, processed at a higher level (a first call above it),
      // take their domains of every level between
      network.lateLevel =
          queuedLevel < network.getStoreLevel() && imposedAt != Integer.MAX_VALUE
              ? Math.max(queuedLevel, imposedAt + 1)
              : Integer.MAX_VALUE;
      for (IntVar variable : queue) {
        VarHandler handler = map.get(variable);
        handler.processEvent(variable, network);
      }
    } finally {
      queue.clear();
      queuedLevel = Integer.MAX_VALUE;
      network.lateLevel = Integer.MAX_VALUE;
      disableQueueVariable = false;
    }
    return changed;
  }

  /** Performs one simplex iteration: run simplex, check feasibility, prune cost min, analyze. */
  private void runOneSimplexIteration(Store store) {
    int result = network.networkSimplex(9999999);

    if (result == -2) {
      throw Store.failException;
    }

    long cost = network.cost(costVariable.max() + 1L);
    if (cost > costVariable.max()) {
      throw Store.failException;
    }
    if (cost > costVariable.min()) {
      costVariable.domain.inMin(store.level, costVariable, (int) cost);
    }

    // Slack between the optimal flow cost and the largest allowed cost. costVariable.min() can be
    // larger than the optimum, so it must not be used here or arcs of valid solutions get pruned.
    long costLimit = costVariable.max() - cost;
    network.pruneNodesWithSmallDegree();
    network.analyze(costLimit);

    if (ASSERTS_ENABLED && !checkFlow(network)) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && !checkStructure(network)) {
      throw new IllegalStateException("Assertion failed");
    }
  }

  /** Prunes cost minimum from current flow cost, then if all vars are ground, prunes cost max. */
  private void finishConsistencyCostPruning(Store store) {
    long cost = network.cost(costVariable.max() + 1L);
    if (cost > costVariable.max()) {
      throw Store.failException;
    }
    if (cost > costVariable.min()) {
      costVariable.domain.inMin(store.level, costVariable, (int) cost);
    }

    // the cost variable is in the map as well, but it is the one being fixed here
    boolean allVarsGround = true;
    for (IntVar v : map.keySet()) {
      if (v != costVariable && !v.singleton()) {
        allVarsGround = false;
        break;
      }
    }
    if (allVarsGround) {
      if (cost < costVariable.min()) {
        // also a cost below the integers, which the cast below would wrap
        throw Store.failException;
      }
      costVariable.domain.inMax(store.level, costVariable, (int) cost);
    }
  }

  @Override
  public void consistency(Store store) {

    if (SHOW_LEVEL) {
      log.debug("");
      log.debug("--------- Level {}", store.level);
      log.debug("");
    }

    if (DO_INSTRUMENTATION) {
      statistics.consistencyCalls++;
    }
    updateGraph();

    int iteration = 0;
    // The pruning of one iteration (of flow variables such as counters) changes arc bounds, which
    // the next iteration must analyse again for the constraint to reach its fixpoint.
    boolean graphChanged = false;
    while (iteration == 0 || graphChanged || network.needsUpdate(costVariable.max())) {

      if (DO_INSTRUMENTATION) {
        statistics.consistencyIterations++;
      }

      iteration++;
      if (SHOW_LEVEL) {
        log.debug("--------- => Iteration {}", iteration);
      }

      runOneSimplexIteration(store);
      graphChanged = updateGraph();
    }

    finishConsistencyCostPruning(store);
  }

  @Override
  public void removeLevel(int level) {
    // variables queued at a level below the removed one keep their changes, which the network has
    // not seen yet; a variable queued at the removed level is then processed with its restored
    // domain, which only sets its arc as it already is
    if (queuedLevel >= level) {
      queue.clear();
      queuedLevel = Integer.MAX_VALUE;
    }
  }

  @Override
  public void removeLevelLate(int level) {

    if (level <= imposedAt) {
      // the constraint went with the level of its imposition: the changes made at that level go
      // too, so that the same object imposed again starts from its whole network
      if (imposedAt != Integer.MAX_VALUE) {
        network.backtrackAll();
      }
      imposedAt = Integer.MAX_VALUE;
      return;
    }

    if (SHOW_LEVEL) {
      log.debug("");
      log.debug("######### Level {}", level);
      log.debug("");
    }

    network.backtrack(level);
  }

  /* Identifiers */
  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : NetworkFlow([");
    for (int i = 0; i < network.nodes.length; i++) {
      result
          .append("(")
          .append(network.nodes[i].name)
          .append(", ")
          .append(network.nodes[i].initialBalance)
          .append(")");
      if (i < network.nodes.length - 1) {
        result.append(", ");
      }
    }

    result.append("], [");
    for (int i = 0; i < network.allArcs.size(); i++) {
      result.append("(");
      result
          .append(network.allArcs.get(i).tail().name)
          .append("->")
          .append(network.allArcs.get(i).head.name);
      // an arc of constant cost and capacity has no companion
      ArcCompanion companion = network.allArcs.get(i).companion;
      if (companion == null || companion.wVar == null) {
        result.append(", ").append(network.allArcs.get(i).cost);
      } else {
        result.append(", ").append(companion.wVar);
      }
      result.append(", ").append(companion == null ? null : companion.xVar);
      result.append(")");
      if (i < network.allArcs.size() - 1) {
        result.append(", ");
      }
    }
    result.append("]");

    result.append(", ").append(costVariable).append("}");
    return result.toString();
  }
}
