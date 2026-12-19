/*
 * ArcCompanion.java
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

import static org.jacop.constraints.netflow.simplex.NetworkSimplex.DELETED_ARC;
import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import org.jacop.constraints.netflow.DomainStructure.Behavior;
import org.jacop.constraints.netflow.simplex.Arc;
import org.jacop.core.Domain;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Var;

/**
 * This class extends the definition of an arc by a lower bound on the capacity and connects the arc
 * to variables that constrain it.
 *
 * <p>The ArcCompanion plays the role of the VarHandler for X- and W-variables. It also provides a
 * hook for S-variables of any
 *
 * @author Robin Steiger and Radoslaw Szymanek
 * @version 5.0
 */
public final class ArcCompanion implements VarHandler, Comparable<ArcCompanion> {

  /** The (forward) arc. */
  final Arc arc;

  /** Current lower capacity of the arc. */
  public int flowOffset;

  /** The FDV for lower and upper capacity. */
  IntVar xVar;

  /** The FDV for lower and upper cost. */
  IntVar wVar;

  /** The associated structure variable. */
  DomainStructure structure;

  /** Identifier for this arc in the structure variable. */
  int arcId;

  /** The pruningScore. */
  int pruningScore;

  /** The lower and upper capacity the arc was built with, which its structure refers to. */
  int builtMin;

  int builtMax;

  /**
   * Constructs an arc companion with the given arc and flow offset.
   *
   * @param arc the forward arc.
   * @param offset the initial lower capacity (flow offset).
   */
  public ArcCompanion(Arc arc, int offset) {
    this.arc = arc;
    this.flowOffset = offset;
  }

  /** {@inheritDoc} */
  @Override
  public String toString() {
    StringBuilder str = new StringBuilder("[offset = " + flowOffset);
    if (xVar != null) {
      str.append(", xVar = ").append(xVar.id);
    }
    if (wVar != null) {
      str.append(", wVar = ").append(wVar.id);
    }
    if (structure != null) {
      str.append(", sVar = ").append(structure.variable.id);
      str.append(", domain = {");
      for (IntDomain d : structure.domains) {
        str.append(d).append(" ");
      }
    }
    return str + "}]";
  }

  /**
   * Changes the lower and upper capacity of the arc in any way, performing the necessary changes to
   * node balance and flow offset functions.
   *
   * @param min the new lower capacity
   * @param max the new upper capacity
   */
  public void changeCapacity(int min, int max) {

    if (ASSERTS_ENABLED && min > max) {
      throw new IllegalStateException(
          String.valueOf("min value must be smaller or equal the maximum value"));
    }

    // the order only matters if intervals (before & after) are
    // non-overlapping
    // (this should never happen during a search or backtracking...)
    // (But let's be defensive about it)
    if (min < flowOffset) {
      changeMinCapacity(min);
      changeMaxCapacity(max);
    } else {
      changeMaxCapacity(max);
      changeMinCapacity(min);
    }
  }

  /**
   * Changes the lower capacity bound of this arc, adjusting node balances and repairing flow if
   * necessary.
   *
   * @param min the new minimum capacity.
   */
  public void changeMinCapacity(int min) {

    // min can be negative: flows below zero are handled through flowOffset
    if (ASSERTS_ENABLED && min > flowOffset + arc.capacity + arc.sister.capacity) {
      throw new IllegalStateException("Assertion failed");
    }

    int delta = min - flowOffset;
    if (delta != 0) {
      // change bounds
      flowOffset = min;
      arc.sister.capacity -= delta;
      arc.tail().balance -= delta;
      arc.head.balance += delta;

      // repair flow if lower bound raises above current flow
      if (arc.sister.capacity < 0) {
        setFlow(min);
        if (ASSERTS_ENABLED && arc.sister.capacity != 0) {
          throw new IllegalStateException("Assertion failed");
        }
      }
    }
  }

  /**
   * Changes the upper capacity bound of this arc, repairing flow if necessary.
   *
   * @param max the new maximum capacity.
   */
  public void changeMaxCapacity(int max) {

    if (ASSERTS_ENABLED && max < flowOffset) {
      throw new IllegalStateException("Assertion failed");
    }

    int residual = arc.capacity;
    int total = flowOffset + residual + arc.sister.capacity;

    int delta = total - max;
    if (delta != 0) {
      // change residual capacity
      arc.capacity -= delta;

      // repair flow if upper bound falls below current flow
      if (arc.capacity < 0) {
        setFlow(max);
        if (ASSERTS_ENABLED && arc.capacity != 0) {
          throw new IllegalStateException("Assertion failed");
        }
      }
    }
  }

  /**
   * Returns the list of integer variables (capacity and/or cost) associated with this arc.
   *
   * @return list of associated variables.
   */
  public List<IntVar> listVariables() {

    // It is called only in constructors, no need to make it extra efficient.

    if (xVar != null) {
      if (wVar != null) {
        return Arrays.asList(xVar, wVar);
      } else {
        return List.of(xVar);
      }
    } else if (wVar != null) {
      return List.of(wVar);
    } else {
      return Collections.emptyList();
    }
  }

  /**
   * Processes a bound event on a capacity or cost variable, updating the arc and network
   * accordingly.
   *
   * @param variable the variable whose domain has changed.
   * @param network the mutable network to update.
   */
  public void processEvent(IntVar variable, MutableNetwork network) {

    // arc already deleted ?
    // (This can happen if the arc is attached to an S-variable)

    // Capacity variable was bounded
    if (variable == xVar && arc.index != DELETED_ARC) {
      // Interaction with structure variable
      // Note: this may throw a failException

      // a value removed inside the domain leaves the capacity unchanged
      int lower = flowOffset;
      int upper = lower + arc.capacity + arc.sister.capacity;
      if (!xVar.singleton() && xVar.min() == lower && xVar.max() == upper) {
        return;
      }

      boolean updated = false;

      if (structure != null && !structure.isGrounded(arcId)) {
        updated = updateSvar(network.getStoreLevel());
      }

      // the bounds have changed, so the capacity changes for sure
      changeCapacity(xVar.min(), xVar.max());
      network.modified(this);
      if (xVar.singleton()) {
        network.remove(arc);
        // the arc leaves its structure too, so that putting it back on backtracking ungrounds it
        if (structure != null && !structure.isGrounded(arcId)) {
          structure.groundRemovedArc(arcId);
        }
      }

      // process changes on s-variable
      if (updated) {
        structure.processEvent(structure.variable, network);
      }
    } else if (variable == wVar) { // Weight variable was bounded
      // get new cost
      int newCost = wVar.min();

      // increase cost to new bound
      if (arc.cost != newCost) {

        // deleted arc, maintain costOffset
        if (arc.index == DELETED_ARC) {
          int deltaCost = newCost - arc.cost;
          int flow = flowOffset + arc.sister.capacity;
          network.changeCostOffset((long) flow * deltaCost);
        } /*else if (flowOffset != 0) {
                int deltaCost = newCost - arc.cost;
            int flow = flowOffset;
            network.changeCostOffset((long) flow * (long) deltaCost);
          }*/

        arc.cost = newCost;
        arc.sister.cost = -newCost;
        network.modified(this);
      }
    }
  }

  /**
   * Restores the capacity and weight of the arc after backtracking.
   *
   * @param network the network
   */
  public void restore(MutableNetwork network) {

    restoreWeight(network);

    // a deleted arc keeps the bounds and flow it was removed with, which putting it back adds to
    // the balances again: a structure grounds an arc at a flow inside bounds its variable no
    // longer has
    if (xVar != null && arc.index != DELETED_ARC) {
      changeCapacity(xVar.min(), xVar.max());
    }
  }

  /**
   * Restores the weight of the arc from its weight variable.
   *
   * @param network the network
   */
  void restoreWeight(MutableNetwork network) {

    if (wVar != null) {

      int newCost = wVar.min();

      // deleted arc, maintain costOffset
      if (arc.index == DELETED_ARC) {
        int deltaCost = newCost - arc.cost;
        int flow = flowOffset + arc.sister.capacity;
        network.changeCostOffset((long) flow * deltaCost);
      } /*else if (flowOffset != 0) {
             int deltaCost = newCost - arc.cost;
          int flow = flowOffset;
          network.changeCostOffset((long) flow * (long) deltaCost);
        }*/
      arc.cost = newCost;
      arc.sister.cost = -newCost;
    }
  }

  /**
   * Forces the flow to a given value (within capacity bounds).
   *
   * @param flow the new flow value
   */
  public void setFlow(int flow) {

    int currentFlow = flowOffset + arc.sister.capacity;
    if (ASSERTS_ENABLED && flowOffset > flow) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && flow > currentFlow + arc.capacity) {
      throw new IllegalStateException("Assertion failed");
    }

    int delta = flow - currentFlow;

    if (delta != 0) {
      arc.capacity -= delta;
      arc.sister.capacity += delta;

      arc.tail().deltaBalance -= delta;
      arc.head.deltaBalance += delta;

      arc.tail().balance += delta;
      arc.head.balance -= delta;
    }
  }

  /**
   * Returns the pruning event type that triggers processing for the given variable.
   *
   * @param v the variable to get the pruning event for.
   * @return the pruning event constant (ANY for X-variables, BOUND for W-variables).
   */
  public int getPruningEvent(Var v) {
    // X-variables of a node with two arcs are kept equal up to a shift, so a value removed inside
    // the domain of one must be removed from the other one as well.
    return v == xVar ? IntDomain.ANY : IntDomain.BOUND;
  }

  /**
   * Interaction with structure variable.
   *
   * @param level current store level
   * @return whether the domain of the s-variable has been updated
   */
  private boolean updateSvar(int level) {
    // lower and upper capacity bounds
    // they are assumed to be unchanged since the begin of the search
    int lower = flowOffset;
    int upper = lower + arc.capacity + arc.sister.capacity;
    boolean updated = false;

    // case: x > l
    if (xVar.min() > lower) {
      // apply ACTIVE rule to x variable
      // (d_i inter S = S) => (x = u)
      if (structure.behavior == Behavior.PRUNE_BOTH) {
        xVar.domain.in(level, xVar, upper, upper);
      }

      // apply INACTIVE rule to s variable
      // (x > l) => (d_i inter S = S)
      if (structure.behavior != Behavior.PRUNE_ACTIVE) {
        IntVar sVar = structure.variable;
        Domain arcDomain = structure.domains[arcId];
        sVar.domain.in(level, sVar, arcDomain);
        updated = true;
      }
    }
    // case: x < u
    if (xVar.max() < upper) {
      // apply INACTIVE rule on x variable
      // (d_i inter S = empty) => (x = l)
      if (structure.behavior == Behavior.PRUNE_BOTH) {
        xVar.domain.in(level, xVar, lower, lower);
      }

      // apply ACTIVE rule on s variable
      // (x < u) => (d_i inter S = empty)
      if (structure.behavior != Behavior.PRUNE_INACTIVE) {
        IntVar sVar = structure.variable;
        // the complement ends at MIN_INT..MAX_INT, and the variable may hold values beyond it
        sVar.domain.inComplement(level, sVar, structure.domains[arcId]);
        updated = true;
      }
    }
    return updated;
  }

  /**
   * Compares this arc companion with another based on deletion status and pruning score.
   *
   * @param that the other arc companion to compare to.
   * @return a negative, zero, or positive integer as this object is less than, equal to, or greater
   *     than the specified object.
   */
  public int compareTo(ArcCompanion that) {
    if (this.arc.index == DELETED_ARC) {
      if (that.arc.index != DELETED_ARC) {
        return 1;
      }
    } else {
      if (that.arc.index == DELETED_ARC) {
        return -1;
      }
    }
    return Integer.compare(that.pruningScore, this.pruningScore);
  }
}
