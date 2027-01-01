/*
 * SubGraphMatch.java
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

import org.jacop.core.IntVar;

/**
 * Induced subgraph matching (MiniZinc's {@code sub_graph_match} and {@code sub_digraph_match} of
 * the JaCoP library): {@code match[i]} is the target node that pattern node i maps to. The map is
 * injective, keeps the node types and keeps adjacency both ways, so the pattern graph is isomorphic
 * to the subgraph its image induces in the target graph. It is {@link GraphMatch} with the roles of
 * the graphs swapped, and is decomposed the same way.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class SubGraphMatch extends GraphMatch {

  /**
   * It constructs an induced subgraph match.
   *
   * @param targetFrom the first end of each target edge.
   * @param targetTo the second end of each target edge.
   * @param patternFrom the first end of each pattern edge.
   * @param patternTo the second end of each pattern edge.
   * @param targetType the type of each target node.
   * @param patternType the type of each pattern node.
   * @param match the target node of each pattern node; node {@code patternBase + i} of the pattern
   *     is {@code match[i]}.
   * @param patternBase the number of the first pattern node.
   * @param targetBase the number of the first target node.
   * @param directed true for directed graphs, whose edges go from the first end to the second.
   */
  public SubGraphMatch(
      int[] targetFrom,
      int[] targetTo,
      int[] patternFrom,
      int[] patternTo,
      int[] targetType,
      int[] patternType,
      IntVar[] match,
      int patternBase,
      int targetBase,
      boolean directed) {
    super(
        "SubGraphMatch",
        MatchGraph.ofEdges(
            "SubGraphMatch",
            "pattern",
            patternType.length,
            patternFrom,
            patternTo,
            patternBase,
            directed),
        patternType,
        MatchGraph.ofEdges(
            "SubGraphMatch",
            "target",
            targetType.length,
            targetFrom,
            targetTo,
            targetBase,
            directed),
        targetType,
        match,
        targetBase);
  }
}
