/*
 * Network.java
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
import java.util.Iterator;
import java.util.LinkedHashSet;
import java.util.List;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.netflow.simplex.Arc;
import org.jacop.constraints.netflow.simplex.NetworkSimplex;
import org.jacop.constraints.netflow.simplex.Node;
import org.jacop.core.Store;
import org.jacop.core.TimeStampInt;

/**
 * This class extends the minimum-cost flow network by providing operations and data structures for
 * removal and modification of arcs.
 *
 * @author Robin Steiger and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class Network extends NetworkSimplex implements MutableNetwork {

  private static final boolean SHOW_CHANGES = false;

  // Data structure for arc removal

  /** List of deleted arcs (contains no duplicates). */
  public final List<Arc> deletedArcs;

  /** List of modified arcs (may contain duplicates). */
  public final List<ArcCompanion> modifiedArcs;

  /** Set of arcs modified at current level. */
  public final LinkedHashSet<ArcCompanion> lastModifiedArcs;

  // Data structure for arc modification
  // (similar to geost constraint)
  /** Number of deleted arcs at each level. */
  public TimeStampInt deletedSize;

  /** Cost due to deleted arcs. */
  long costOffset;

  /** Number of modified arcs at each level. */
  public TimeStampInt modifiedSize;

  /**
   * The lowest level of the variable changes being processed, when below the store level: the store
   * may raise its level before a consistency (Store.raiseLevelBeforeConsistency), so changes of
   * level l are processed at level l + 1. The arcs then modified are recorded at l + 1, whose
   * removal restores them from the domains of level l, and they must be restored again when l is
   * removed, and at every level between. The variables queued at imposition and processed by a
   * first call above it count as changes of the level above the imposition.
   */
  int lateLevel = Integer.MAX_VALUE;

  /**
   * Arcs modified for changes of a lower level, with the lowest level whose removal restores them;
   * the removal of each level above it restores them too.
   */
  private final List<ArcCompanion> lateArcs = new ArrayList<>();

  private final List<Integer> lateArcLevels = new ArrayList<>();

  // Data structure for pruning

  /** The store. */
  Store store;

  /**
   * Constructs a network with the given nodes and arcs.
   *
   * @param nodes the list of nodes in the network.
   * @param arcs the list of arcs in the network.
   */
  public Network(List<Node> nodes, List<Arc> arcs) {

    super(nodes, arcs);
    this.deletedArcs = new ArrayList<>();
    this.modifiedArcs = new ArrayList<>();
    this.lastModifiedArcs = new LinkedHashSet<>();
    this.costOffset = 0L;
    for (Arc arc : allArcs) {
      if (arc.companion != null) {
        arc.companion.builtMin = arc.companion.flowOffset;
        arc.companion.builtMax = arc.companion.flowOffset + arc.capacity + arc.sister.capacity;
      }
    }
  }

  /**
   * Initializes the network with the given constraint store, setting up timestamps for
   * backtracking.
   *
   * @param store the constraint store used for backtracking support.
   */
  public void initialize(Store store) {

    this.store = store;
    lateArcs.clear();
    lateArcLevels.clear();
    this.deletedSize = new TimeStampInt(store, 0);
    this.modifiedSize = new TimeStampInt(store, 0);
  }

  // adds an arc at its lower or upper bound
  private void add(Arc arc) {

    if (ASSERTS_ENABLED && !arc.forward) {
      throw new IllegalStateException("Assertion failed");
    }

    if (ASSERTS_ENABLED && arc.capacity != 0 && arc.sister.capacity != 0) {
      throw new IllegalStateException("Assertion failed");
    }

    if (SHOW_CHANGES) {
      log.debug("Adding arc: {}", arc);
    }

    // adjust node balance
    int flow = arc.sister.capacity;
    if (flow > 0) {
      arc.tail().balance += flow;
      arc.head.balance -= flow;
    }

    // add to non-tree arcs
    addArc(arc);
    costOffset -= arc.longCost();

    if (arc.companion != null && arc.companion.structure != null) {
      arc.companion.structure.ungroundArc(arc.companion.arcId);
    }
  }

  // removes an arc at its lower or upper bound
  /**
   * Removes an arc from the network at its lower or upper bound.
   *
   * @param arc the arc to remove from the network.
   */
  @Override
  public void remove(Arc arc) {

    if (!arc.forward) {
      arc = arc.sister;
    }

    if (ASSERTS_ENABLED && arc.capacity != 0 && arc.sister.capacity != 0) {
      throw new IllegalStateException(String.valueOf("Arc not at lower or upper bound"));
    }
    if (ASSERTS_ENABLED && !checkFlow(this)) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && !checkStructure(this)) {
      throw new IllegalStateException("Assertion failed");
    }

    if (SHOW_CHANGES) {
      log.debug("Before removing arc: {}", arc);
    }

    // Remove arc from tree, if it is a tree arc

    if (arc.index == TREE_ARC /* && !dualPivot(arc) */) {
      Node tail = arc.tail();
      // pointing upwards
      if (tail.parent == arc.head) {
        updateTree(arc.sister, tail.artificial);
      } else { // pointing downwards
        if (ASSERTS_ENABLED && arc.head.parent != tail) {
          throw new IllegalStateException("Assertion failed");
        }
        updateTree(arc, arc.head.artificial);
      }
    }

    // Remove arc from graph
    removeArc(arc);

    // adjust node balance
    int flow = arc.sister.capacity;
    if (flow > 0) {
      arc.tail().balance -= flow;
      arc.head.balance += flow;
    }

    // register infeasible nodes
    if (arc.head.deltaBalance != 0) {
      infeasibleNodes.add(arc.head);
    }
    if (arc.tail().deltaBalance != 0) {
      infeasibleNodes.add(arc.tail());
    }

    // add arc to deleted arcs data structure
    costOffset += arc.longCost();
    arc.index = arc.sister.index = DELETED_ARC;
    deletedArcs.add(arc);
    deletedSize.update(deletedArcs.size());
  }

  /**
   * Records that an arc has been modified, registering any infeasible nodes.
   *
   * @param companion the arc companion associated with the modified arc.
   */
  @Override
  public void modified(ArcCompanion companion) {

    if (lateLevel < store.level) {
      lateArcs.add(companion);
      lateArcLevels.add(lateLevel);
    }

    if (lastModifiedArcs.add(companion)) {
      modifiedArcs.add(companion);
      modifiedSize.update(modifiedArcs.size());
    }

    // register infeasible nodes
    Arc arc = companion.arc;
    if (arc.head.deltaBalance != 0) {
      infeasibleNodes.add(arc.head);
    }
    if (arc.tail().deltaBalance != 0) {
      infeasibleNodes.add(arc.tail());
    }

    if (SHOW_CHANGES) {
      log.debug("  modified arc: {}, time = {}", companion.arc, modifiedSize.stamp());
    }
  }

  /** Increases the search level, clearing the set of last modified arcs if needed. */
  public void increaseLevel() {

    if (modifiedSize.stamp() < store.level) {
      lastModifiedArcs.clear();
    }
  }

  /**
   * Backtracks the network by restoring deleted and modified arcs to their previous state.
   *
   * @param level the removed level.
   */
  public void backtrack(int level) {

    // Arcs modified at the removed levels are no longer modified at the current level. Without
    // this, an arc modified at a deeper level and then again at the current level (for example by
    // a consistency call after search returned to this level) is not recorded and is not restored
    // when the current level is removed.
    lastModifiedArcs.clear();

    // restore deleted arcs
    int size = deletedSize.value();
    for (int i = deletedArcs.size() - 1; i >= size; i--) {
      add(deletedArcs.remove(i));
    }

    // restore modified arcs
    size = modifiedSize.value();
    for (int i = modifiedArcs.size() - 1; i >= size; i--) {
      ArcCompanion companion = modifiedArcs.remove(i);
      restore(companion);
    }

    // arcs modified at a higher level for changes of this level or of a level between it and the
    // higher one: they are restored from the domains below each such level as it goes
    for (int i = lateArcs.size() - 1; i >= 0; i--) {
      if (lateArcLevels.get(i) >= level) {
        lateArcLevels.remove(i);
        restore(lateArcs.remove(i));
      } else {
        restore(lateArcs.get(i));
      }
    }
  }

  /**
   * Restores every arc deleted or modified since the network was initialized, when the level at
   * which its constraint was imposed is removed: the time stamps of the sizes have no value below
   * that level, and the network must be whole for a later imposition of the same constraint.
   */
  public void backtrackAll() {
    lastModifiedArcs.clear();
    for (int i = deletedArcs.size() - 1; i >= 0; i--) {
      add(deletedArcs.remove(i));
    }
    for (int i = modifiedArcs.size() - 1; i >= 0; i--) {
      restore(modifiedArcs.remove(i));
    }
    for (int i = lateArcs.size() - 1; i >= 0; i--) {
      lateArcLevels.remove(i);
      restore(lateArcs.remove(i));
    }
  }

  /**
   * Sets the capacity and weight of every arc from the current domains of its variables, as when
   * the network was built: an imposition after the domains changed (an object imposed again lower
   * after its level was removed, or imposed after decisions) is not told of those changes. An arc
   * of a domain structure gets back the bounds it was built with (backtrackAll restored it from the
   * domains below the removed imposition): the structure ties its sub-domain to the flow at those
   * bounds, so the imposition queues its flow variable as an event instead.
   */
  public void restoreAll() {
    for (Arc arc : allArcs) {
      if (arc.companion != null) {
        if (arc.companion.structure != null && arc.companion.xVar != null) {
          arc.companion.restoreWeight(this);
          if (arc.index != DELETED_ARC) {
            arc.companion.changeCapacity(arc.companion.builtMin, arc.companion.builtMax);
            settle(arc);
          }
        } else {
          restore(arc.companion);
        }
      }
    }
  }

  // restores an arc that was modified
  private void restore(ArcCompanion companion) {

    Arc arc = companion.arc;

    if (SHOW_CHANGES) {
      log.debug("Before restore: {}, time = {}", companion.arc, modifiedSize.stamp());
    }

    companion.restore(this);
    settle(arc);

    if (SHOW_CHANGES) {
      log.debug("After restore: {}", companion.arc);
    }
  }

  // puts an arc whose bounds changed back at a bound, or into the flow of the tree
  private void settle(Arc arc) {

    // a late arc restored from a domain narrowed at a level the network has not processed yet
    // may move its flow out of the bounds; the simplex repairs the balances of its nodes
    if (arc.head.deltaBalance != 0) {
      infeasibleNodes.add(arc.head);
    }
    if (arc.tail().deltaBalance != 0) {
      infeasibleNodes.add(arc.tail());
    }

    // at upper bound
    if (arc.capacity == 0) {
      if (arc.index >= 0) {
        lower[arc.index] = arc.sister;
      }
    } else if (arc.sister.capacity == 0) { // at lower bound
      if (arc.index >= 0) {
        lower[arc.index] = arc;
      }
    } else { // at neither bound
      if (arc.index != TREE_ARC) {
        if (arc.reducedCost() <= 0) {
          primalStep(arc);
        } else {
          primalStep(arc.sister);
        }
      }
    }

    if (ASSERTS_ENABLED && !checkFlow(this)) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && !checkStructure(this)) {
      throw new IllegalStateException("Assertion failed");
    }
  }

  /**
   * Adjusts the cost offset by the given delta value.
   *
   * @param delta the amount to add to the current cost offset.
   */
  public void changeCostOffset(long delta) {
    costOffset += delta;
  }

  @Override
  public long cost(long cutoff) {
    return costOffset + super.cost(cutoff);
  }

  @Override
  public int getStoreLevel() {
    return store.level;
  }

  /**
   * Checks whether the network needs to be updated due to infeasible nodes or excessive cost.
   *
   * @param maxCost the maximum allowed cost for the current flow.
   * @return true if the network has infeasible nodes or cost exceeds the maximum.
   */
  public boolean needsUpdate(int maxCost) {
    // Are there any infeasible node balances ?
    Iterator<Node> it = infeasibleNodes.iterator();
    while (it.hasNext()) {
      Node node = it.next();
      if (node.deltaBalance != 0) {
        return true;
      }
      it.remove();
    }
    // Is the current flow more expensive than allowed ?
    return cost(maxCost + 1L) > maxCost;
  }
}
