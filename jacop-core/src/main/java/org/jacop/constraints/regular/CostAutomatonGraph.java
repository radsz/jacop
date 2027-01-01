/*
 * CostAutomatonGraph.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2026 Radoslaw Szymanek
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

package org.jacop.constraints.regular;

import java.util.Arrays;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;

/**
 * A deterministic finite automaton with transition costs unfolded over a word into a layered graph,
 * shared by {@link CostRegular} and {@link MultiCostRegular}. A forward pass collects the states
 * reachable at each level, a backward pass keeps the states from which a final state can be
 * reached, and the edges between kept states are created level by level. Each edge keeps the state
 * and the symbol of its transition, so a constraint can look up its costs.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class CostAutomatonGraph {

  /** Nodes of level l are levelNodeStart[l]..levelNodeStart[l+1]-1; node 0 is the source. */
  final int[] levelNodeStart;

  /** Edges of level l are edgeStart[l]..edgeStart[l+1]-1. */
  final int[] edgeStart;

  /**
   * The values labelling edges of level l are slotValue[levelSlotStart[l]..levelSlotStart[l+1]-1].
   */
  final int[] levelSlotStart;

  final int[] slotValue;

  final int[] edgeSource;
  final int[] edgeTarget;
  final int[] edgeSlot;
  final int[] edgeState;
  final int[] edgeSymbol;

  /**
   * It unfolds the automaton over the current domains of the word.
   *
   * @param list the variables whose values form the word.
   * @param transition the successor of state q on value firstValue + j is transition[q][j], or -1.
   * @param firstValue the value of the first column of transition.
   * @param initialState the initial state.
   * @param finalStates the accepting states.
   */
  CostAutomatonGraph(
      IntVar[] list, int[][] transition, int firstValue, int initialState, int[] finalStates) {
    int levels = list.length;
    int states = transition.length;
    int symbols = transition[0].length;

    boolean[] accepting = new boolean[states];
    for (int q : finalStates) {
      accepting[q] = true;
    }

    // Values of each level that are in the domain and in the alphabet.
    int[][] values = new int[levels][];
    for (int level = 0; level < levels; level++) {
      values[level] = symbolsIn(list[level].dom(), firstValue, symbols);
    }

    int[][] kept = kept(values, transition, reachable(values, transition, initialState, accepting));

    levelNodeStart = new int[levels + 2];
    for (int level = 0; level <= levels; level++) {
      levelNodeStart[level + 1] = levelNodeStart[level] + kept[level].length;
    }

    // Edges and slots, level by level.
    edgeStart = new int[levels + 1];
    levelSlotStart = new int[levels + 1];
    EdgeList edges = new EdgeList(transition, states, symbols);
    for (int level = 0; level < levels; level++) {
      edgeStart[level] = edges.edgeCount;
      levelSlotStart[level] = edges.slotCount;
      edges.addLevel(
          values[level], kept[level], kept[level + 1], levelNodeStart, level, firstValue);
    }
    edgeStart[levels] = edges.edgeCount;
    levelSlotStart[levels] = edges.slotCount;

    edgeSource = Arrays.copyOf(edges.edges[0], edges.edgeCount);
    edgeTarget = Arrays.copyOf(edges.edges[1], edges.edgeCount);
    edgeSlot = Arrays.copyOf(edges.edges[2], edges.edgeCount);
    edgeState = Arrays.copyOf(edges.edges[3], edges.edgeCount);
    edgeSymbol = Arrays.copyOf(edges.edges[4], edges.edgeCount);
    slotValue = Arrays.copyOf(edges.slots, edges.slotCount);
  }

  /**
   * It returns the symbols j of the alphabet whose value firstValue + j is in the domain, in
   * increasing order. A domain wider than the alphabet (a var int has 2^30 values) is asked for
   * each symbol, a smaller one is enumerated.
   */
  private static int[] symbolsIn(IntDomain dom, int firstValue, int symbols) {
    return dom.getSize() > symbols
        ? symbolsContained(dom, firstValue, symbols)
        : symbolsEnumerated(dom, firstValue, symbols);
  }

  private static int[] symbolsContained(IntDomain dom, int firstValue, int symbols) {
    int[] buffer = new int[Math.max(0, Math.min(dom.getSize(), symbols))];
    int count = 0;
    for (int j = 0; j < symbols && (long) firstValue + j <= Integer.MAX_VALUE; j++) {
      if (dom.contains(firstValue + j)) {
        buffer[count++] = j;
      }
    }
    return Arrays.copyOf(buffer, count);
  }

  private static int[] symbolsEnumerated(IntDomain dom, int firstValue, int symbols) {
    int[] buffer = new int[Math.max(0, Math.min(dom.getSize(), symbols))];
    int count = 0;
    for (var e = dom.valueEnumeration(); e.hasMoreElements(); ) {
      int v = e.nextElement();
      if (v >= firstValue && (long) v - firstValue < symbols) {
        buffer[count++] = v - firstValue;
      }
    }
    return Arrays.copyOf(buffer, count);
  }

  /** Forward pass: the states reachable at each level (and accepting at the last). */
  private static int[][] reachable(
      int[][] values, int[][] transition, int initialState, boolean[] accepting) {
    int levels = values.length;
    int[][] reachable = new int[levels + 1][];
    boolean[] marked = new boolean[transition.length];
    int[] buffer = new int[transition.length];
    reachable[0] = new int[] {initialState};
    for (int level = 0; level < levels; level++) {
      boolean last = level == levels - 1;
      reachable[level + 1] =
          successors(
              reachable[level], values[level], transition, last ? accepting : null, marked, buffer);
    }
    if (levels == 0 && !accepting[initialState]) {
      reachable[0] = new int[0];
    }
    return reachable;
  }

  // the successors of the states on the values, each once, accepting ones only when given
  private static int[] successors(
      int[] from,
      int[] values,
      int[][] transition,
      boolean[] accepting,
      boolean[] marked,
      int[] buffer) {
    int count = 0;
    for (int q : from) {
      for (int j : values) {
        int t = transition[q][j];
        if (t >= 0 && !marked[t] && (accepting == null || accepting[t])) {
          marked[t] = true;
          buffer[count++] = t;
        }
      }
    }
    for (int i = 0; i < count; i++) {
      marked[buffer[i]] = false;
    }
    return Arrays.copyOf(buffer, count);
  }

  /** Backward pass: keep the states with a transition to a kept state of the next level. */
  private static int[][] kept(int[][] values, int[][] transition, int[][] reachable) {
    int levels = values.length;
    int[][] kept = new int[levels + 1][];
    kept[levels] = reachable[levels];
    int[] position = new int[transition.length];
    Arrays.fill(position, -1);
    int[] buffer = new int[transition.length];
    for (int level = levels - 1; level >= 0; level--) {
      setPositions(position, kept[level + 1]);
      int count = 0;
      for (int q : reachable[level]) {
        if (hasKeptSuccessor(transition[q], values[level], position)) {
          buffer[count++] = q;
        }
      }
      kept[level] = Arrays.copyOf(buffer, count);
      clearPositions(position, kept[level + 1]);
    }
    return kept;
  }

  // the position of each state of the level, -1 for the other states
  private static void setPositions(int[] position, int[] states) {
    for (int i = 0; i < states.length; i++) {
      position[states[i]] = i;
    }
  }

  private static void clearPositions(int[] position, int[] states) {
    for (int t : states) {
      position[t] = -1;
    }
  }

  // whether a transition of the row on one of the values reaches a state with a position
  private static boolean hasKeptSuccessor(int[] row, int[] values, int[] position) {
    for (int j : values) {
      int t = row[j];
      if (t >= 0 && position[t] >= 0) {
        return true;
      }
    }
    return false;
  }

  /** The edges and the slots of the graph, added level by level. */
  private static final class EdgeList {

    final int[][] transition;

    /** Source, target, slot, state and symbol of each edge. */
    int[][] edges = new int[5][16];

    int edgeCount;

    int[] slots = new int[16];

    int slotCount;

    final int[] slotOf;

    final int[] position;

    EdgeList(int[][] transition, int states, int symbols) {
      this.transition = transition;
      slotOf = new int[symbols];
      position = new int[states];
      Arrays.fill(position, -1);
    }

    // adds the slots and the edges between the kept states of a level and of the next one
    void addLevel(
        int[] values, int[] kept, int[] keptNext, int[] levelNodeStart, int level, int firstValue) {
      setPositions(position, keptNext);
      Arrays.fill(slotOf, -1);
      // Slots in increasing order of values.
      for (int j : values) {
        if (isUsed(j, kept)) {
          if (slotCount == slots.length) {
            slots = Arrays.copyOf(slots, 2 * slotCount);
          }
          slotOf[j] = slotCount;
          slots[slotCount++] = firstValue + j;
        }
      }
      for (int i = 0; i < kept.length; i++) {
        addEdges(kept[i], values, levelNodeStart[level] + i, levelNodeStart[level + 1]);
      }
      clearPositions(position, keptNext);
    }

    // whether a kept state has a transition on symbol j to a kept state of the next level
    private boolean isUsed(int j, int[] kept) {
      for (int q : kept) {
        int t = transition[q][j];
        if (t >= 0 && position[t] >= 0) {
          return true;
        }
      }
      return false;
    }

    // adds the edges of state q, node source, to the kept states of the next level
    private void addEdges(int q, int[] values, int source, int nextStart) {
      for (int j : values) {
        int t = transition[q][j];
        if (t < 0 || position[t] < 0) {
          continue;
        }
        if (edgeCount == edges[0].length) {
          for (int k = 0; k < edges.length; k++) {
            edges[k] = Arrays.copyOf(edges[k], 2 * edgeCount);
          }
        }
        edges[0][edgeCount] = source;
        edges[1][edgeCount] = nextStart + position[t];
        edges[2][edgeCount] = slotOf[j];
        edges[3][edgeCount] = q;
        edges[4][edgeCount] = j;
        edgeCount++;
      }
    }
  }

  /** The number of nodes. */
  int nodes() {
    return levelNodeStart[levelNodeStart.length - 1];
  }

  /** The number of edges. */
  int edges() {
    return edgeSource.length;
  }

  /** The numbers of edges of each level. */
  int[] edgesPerLevel() {
    int[] result = new int[edgeStart.length - 1];
    for (int level = 0; level < result.length; level++) {
      result[level] = edgeStart[level + 1] - edgeStart[level];
    }
    return result;
  }

  /**
   * It appends the word and the automaton of a cost regular constraint to its description.
   *
   * @param result the description so far, ending with the constraint's id.
   * @param list the word.
   * @param transition the transition table.
   * @param firstValue the value of the first column.
   * @param initialState the initial state.
   * @param finalStates the accepting states.
   * @return result.
   */
  static StringBuilder describe(
      StringBuilder result,
      IntVar[] list,
      int[][] transition,
      int firstValue,
      int initialState,
      int[] finalStates) {
    result.append("([");
    for (int i = 0; i < list.length; i++) {
      result.append(list[i].id()).append(i + 1 < list.length ? ", " : "");
    }
    result.append("], transition=").append(Arrays.deepToString(transition));
    result.append(", firstValue=").append(firstValue);
    result.append(", initialState=").append(initialState);
    result.append(", finalStates=").append(Arrays.toString(finalStates));
    return result;
  }

  /**
   * It checks the automaton and the costs of a cost regular constraint.
   *
   * @param name the constraint named in the messages.
   * @param length the length of the word.
   * @param transition the transition table.
   * @param firstValue the value of the first column.
   * @param initialState the initial state.
   * @param finalStates the accepting states.
   * @param costs the cost matrices, one per position of the word.
   * @throws IllegalArgumentException if a state, a row or a matrix is out of shape.
   */
  static void check(
      String name,
      int length,
      int[][] transition,
      int firstValue,
      int initialState,
      int[] finalStates,
      int[][][] costs) {
    int states = transition.length;
    if (states == 0) {
      throw new IllegalArgumentException(name + ": the automaton has no states");
    }
    int symbols = transition[0] == null ? 0 : transition[0].length;
    if (initialState < 0 || initialState >= states) {
      throw new IllegalArgumentException(
          name + ": initial state " + initialState + " is not a state");
    }
    for (int q : finalStates) {
      if (q < 0 || q >= states) {
        throw new IllegalArgumentException(name + ": final state " + q + " is not a state");
      }
    }
    for (int[] row : transition) {
      if (row == null || row.length != symbols) {
        throw new IllegalArgumentException(name + ": transition rows must have equal lengths");
      }
      for (int t : row) {
        if (t < -1 || t >= states) {
          throw new IllegalArgumentException(name + ": transition to " + t + " is not a state");
        }
      }
    }
    if (costs == null || costs.length != length) {
      throw new IllegalArgumentException(name + ": costs must have one matrix per variable");
    }
    for (int[][] matrix : costs) {
      if (matrix == null || matrix.length != states) {
        throw new IllegalArgumentException(name + ": costs must have a row per state");
      }
      for (int[] row : matrix) {
        if (row == null || row.length != symbols) {
          throw new IllegalArgumentException(name + ": costs must have a column per value");
        }
      }
    }
    if ((long) firstValue + symbols - 1 > IntDomain.MAX_INT) {
      throw new IllegalArgumentException(name + ": values out of range");
    }
  }
}
