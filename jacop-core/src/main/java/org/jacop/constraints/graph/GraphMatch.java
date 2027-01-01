/*
 * GraphMatch.java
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

package org.jacop.constraints.graph;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.constraints.In;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * Graph matching (MiniZinc's {@code graph_match} and {@code digraph_match} of the JaCoP library):
 * {@code match[i]} is the pattern node that target node i maps to. The map is injective, keeps the
 * node types and keeps adjacency both ways: two distinct target nodes are adjacent (for a directed
 * graph, by an edge in the same direction) exactly when their images are. When the two graphs have
 * as many nodes it is a graph isomorphism; otherwise the target graph is isomorphic to the subgraph
 * its image induces in the pattern graph. Self-loops are ignored, as in the MiniZinc decomposition,
 * which compares only distinct nodes.
 *
 * <p>It is decomposed into
 *
 * <ul>
 *   <li>the domain of each {@code match[i]}: the pattern nodes of the type of node i that have, for
 *       every kind of relation (no edge, an edge out, an edge in, edges both ways), at least as
 *       many other nodes of that kind as node i (an injective map that keeps the relations maps the
 *       nodes of each kind around i to distinct nodes of the same kind around its image);
 *   <li>{@link Alldistinct} on {@code match}, unless a variable is repeated (then {@link
 *       InducedSubgraphMatch} alone rules out equal images);
 *   <li>{@link InducedSubgraphMatch}, the forward checking of the relations.
 * </ul>
 *
 * <p>The degree and label filtering and the forward checking follow Zampelli, Deville and Solnon,
 * Solving subgraph isomorphism problems with constraint programming, Constraints 15(3), 2010.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class GraphMatch extends DecomposedConstraint<Constraint> {

  final MatchGraph source;
  final int[] sourceType;
  final MatchGraph target;
  final int[] targetType;
  final IntVar[] match;
  final int base;

  /**
   * It constructs a graph match. Target and pattern nodes are numbered from {@code base}; node
   * {@code base + i} of the target graph is {@code match[i]}.
   *
   * @param targetFrom the first end of each target edge.
   * @param targetTo the second end of each target edge.
   * @param patternFrom the first end of each pattern edge.
   * @param patternTo the second end of each pattern edge.
   * @param targetType the type of each target node.
   * @param patternType the type of each pattern node.
   * @param match the pattern node of each target node.
   * @param base the number of the first node of both graphs.
   * @param directed true for directed graphs, whose edges go from the first end to the second.
   */
  public GraphMatch(
      int[] targetFrom,
      int[] targetTo,
      int[] patternFrom,
      int[] patternTo,
      int[] targetType,
      int[] patternType,
      IntVar[] match,
      int base,
      boolean directed) {
    this(
        "GraphMatch",
        MatchGraph.ofEdges(
            "GraphMatch", "target", targetType.length, targetFrom, targetTo, base, directed),
        targetType,
        MatchGraph.ofEdges(
            "GraphMatch", "pattern", patternType.length, patternFrom, patternTo, base, directed),
        patternType,
        match,
        base);
  }

  /**
   * It constructs the match of the nodes of a source graph into a target graph.
   *
   * @param name the constraint, for the error messages.
   * @param source the graph whose node i is {@code match[i]}.
   * @param sourceType the type of each source node.
   * @param target the graph the source nodes map to.
   * @param targetType the type of each target node.
   * @param match the image of each source node, a target node number from base.
   * @param base the number of the first target node.
   */
  GraphMatch(
      String name,
      MatchGraph source,
      int[] sourceType,
      MatchGraph target,
      int[] targetType,
      IntVar[] match,
      int base) {
    checkInputForNullness("match", match);
    if (match.length != source.n || sourceType.length != source.n) {
      throw new IllegalArgumentException(
          name
              + " needs one variable and one type for each of the "
              + source.n
              + " nodes whose images it finds, got "
              + match.length
              + " variables and "
              + sourceType.length
              + " types");
    }
    if (targetType.length != target.n) {
      throw new IllegalArgumentException(
          name + " needs one type for each of the " + target.n + " nodes it maps to");
    }
    this.source = source;
    this.sourceType = Arrays.copyOf(sourceType, sourceType.length);
    this.target = target;
    this.targetType = Arrays.copyOf(targetType, targetType.length);
    this.match = Arrays.copyOf(match, match.length);
    this.base = base;
  }

  @Override
  public void imposeDecomposition(Store store) {
    for (Constraint c : decompose(store)) {
      store.impose(c, queueIndex);
    }
  }

  @Override
  public List<Constraint> decompose(Store store) {
    List<Constraint> result = new ArrayList<>();
    boolean noImage = false;
    for (int i = 0; i < source.n; i++) {
      IntervalDomain d = candidates(i);
      result.add(new In(match[i], d));
      // the Alldistinct below makes tables over every value of the domains, so a match declared
      // var int would fill the memory: the images are narrowed to the candidates first
      IntVar x = match[i];
      if (!x.domain.isIntersecting(d)) {
        noImage = true;
      } else if (!d.contains(x.domain)) {
        x.domain.in(store.level, x, d);
      }
    }
    if (noImage) {
      // a node without an image: the In fails when it is first called
      return result;
    }
    if (distinctVariables()) {
      result.add(new Alldistinct(match));
    }
    result.add(new InducedSubgraphMatch(source, target, match, base));
    return result;
  }

  @Override
  public List<Var> auxiliaryVariables() {
    return Collections.emptyList();
  }

  // the values of the target nodes of node i's type with room for each kind of i's relations
  IntervalDomain candidates(int i) {
    IntervalDomain d = new IntervalDomain();
    int[] need = source.counts[i];
    for (int a = 0; a < target.n; a++) {
      int[] have = target.counts[a];
      if (targetType[a] == sourceType[i]
          && have[0] >= need[0]
          && have[1] >= need[1]
          && have[2] >= need[2]
          && have[3] >= need[3]) {
        d.unionAdapt(base + a);
      }
    }
    return d;
  }

  private boolean distinctVariables() {
    Map<IntVar, Boolean> seen = new IdentityHashMap<>();
    for (IntVar x : match) {
      if (seen.put(x, Boolean.TRUE) != null) {
        return false;
      }
    }
    return true;
  }
}
