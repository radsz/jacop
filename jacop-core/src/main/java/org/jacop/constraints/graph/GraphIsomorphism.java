/*
 * GraphIsomorphism.java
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

import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;

/**
 * Graph isomorphism of directed graphs given by out-neighbour sets (MiniZinc's {@code
 * graph_isomorphism} of the JaCoP library): {@code map[i]} is the target node that pattern node i
 * maps to. The map is injective, keeps the node types and keeps the edges both ways: there is an
 * edge from pattern node i to pattern node j exactly when there is one from {@code map[i]} to
 * {@code map[j]}. With as many target as pattern nodes it is an isomorphism, otherwise an induced
 * subgraph isomorphism. An undirected graph is given by symmetric sets. It is decomposed as {@link
 * GraphMatch}.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class GraphIsomorphism extends GraphMatch {

  /**
   * It constructs a graph isomorphism.
   *
   * @param target the out-neighbours of each target node; target[k] is node targetBase + k. A value
   *     that is no target node is ignored.
   * @param pattern the out-neighbours of each pattern node; pattern[i] is node patternBase + i. A
   *     value that is no pattern node is ignored.
   * @param targetType the type of each target node.
   * @param patternType the type of each pattern node.
   * @param map the target node of each pattern node.
   * @param targetBase the number of the first target node.
   * @param patternBase the number of the first pattern node.
   */
  public GraphIsomorphism(
      IntDomain[] target,
      IntDomain[] pattern,
      int[] targetType,
      int[] patternType,
      IntVar[] map,
      int targetBase,
      int patternBase) {
    super(
        "GraphIsomorphism",
        MatchGraph.ofSets(pattern, patternBase),
        patternType,
        MatchGraph.ofSets(target, targetBase),
        targetType,
        map,
        targetBase);
  }
}
