/*
 * GraphConstraints.java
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

package org.jacop.fz.constraints;

import org.jacop.constraints.graph.BoundedPath;
import org.jacop.constraints.graph.Clique;
import org.jacop.constraints.graph.Dag;
import org.jacop.constraints.graph.GraphIsomorphism;
import org.jacop.constraints.graph.GraphMatch;
import org.jacop.constraints.graph.Path;
import org.jacop.constraints.graph.Reachable;
import org.jacop.constraints.graph.Steiner;
import org.jacop.constraints.graph.SubGraphMatch;
import org.jacop.constraints.graph.Tree;
import org.jacop.constraints.graph.WeightedSpanningTree;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;

/*
 * Generation of graph constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class GraphConstraints implements ParserTreeConstants {

  final Store store;
  final Support support;

  public GraphConstraints(Support support) {
    this.store = support.store;
    this.support = support;
  }

  /**
   * jacop_graph_isomorphism: target, pattern (out-neighbour sets), target_type, pattern_type, map,
   * the first target node and the first pattern node.
   */
  void gen_jacop_graph_isomorphism(SimpleNode node) {
    support.poseDc(
        new GraphIsomorphism(
            support.getSetArray((SimpleNode) node.jjtGetChild(0)),
            support.getSetArray((SimpleNode) node.jjtGetChild(1)),
            ints(node, 2),
            ints(node, 3),
            vars(node, 4),
            integer(node, 5),
            integer(node, 6)));
  }

  /** jacop_graph_match: target, pattern (edge pairs), types, match, the first node. */
  void gen_jacop_graph_match(SimpleNode node) {
    genGraphMatch(node, false);
  }

  /** jacop_digraph_match: as jacop_graph_match, for directed graphs. */
  void gen_jacop_digraph_match(SimpleNode node) {
    genGraphMatch(node, true);
  }

  /**
   * jacop_sub_graph_match: target, pattern (edge pairs), types, match, the first pattern node and
   * the first target node.
   */
  void gen_jacop_sub_graph_match(SimpleNode node) {
    genSubGraphMatch(node, false);
  }

  /** jacop_sub_digraph_match: as jacop_sub_graph_match, for directed graphs. */
  void gen_jacop_sub_digraph_match(SimpleNode node) {
    genSubGraphMatch(node, true);
  }

  private void genGraphMatch(SimpleNode node, boolean directed) {
    int[][] t = ends(ints(node, 0), "jacop_graph_match");
    int[][] p = ends(ints(node, 1), "jacop_graph_match");
    support.poseDc(
        new GraphMatch(
            t[0],
            t[1],
            p[0],
            p[1],
            ints(node, 2),
            ints(node, 3),
            vars(node, 4),
            integer(node, 5),
            directed));
  }

  private void genSubGraphMatch(SimpleNode node, boolean directed) {
    int[][] t = ends(ints(node, 0), "jacop_sub_graph_match");
    int[][] p = ends(ints(node, 1), "jacop_sub_graph_match");
    support.poseDc(
        new SubGraphMatch(
            t[0],
            t[1],
            p[0],
            p[1],
            ints(node, 2),
            ints(node, 3),
            vars(node, 4),
            integer(node, 5),
            integer(node, 6),
            directed));
  }

  /** jacop_clique: graph (edge pairs), c, the first node. */
  void gen_jacop_clique(SimpleNode node) {
    int[][] g = ends(ints(node, 0), "jacop_clique");
    support.pose(new Clique(g[0], g[1], vars(node, 1), integer(node, 2)));
  }

  // the first and the second ends of the edges of a flattened n x 2 edge array
  private static int[][] ends(int[] pairs, String name) {
    if (pairs.length % 2 != 0) {
      throw new IllegalArgumentException(name + ": an edge needs two ends");
    }
    int m = pairs.length / 2;
    int[] from = new int[m];
    int[] to = new int[m];
    for (int e = 0; e < m; e++) {
      from[e] = pairs[2 * e];
      to[e] = pairs[2 * e + 1];
    }
    return new int[][] {from, to};
  }

  // MiniZinc graph globals; node numbers start at base, the smallest index of ns

  // a spanning tree of N nodes has N - 1 edges: N beyond the edges fails before the N nodes are
  // made (2^31 - 1 nodes ran out of memory), and a negative N is an error of the model
  private void spanningTreeNodes(SimpleNode node, String name) {
    int n = integer(node, 0);
    if (n < 0) {
      throw new IllegalArgumentException(name + ": the number of nodes is negative");
    }
    int edges = ints(node, 1).length;
    // a spanning tree has a root, so a graph without nodes has none (as in the standard
    // decomposition, whose root ranges over 1..N)
    if (n == 0 || n - 1L > edges && ints(node, 2).length == edges) {
      throw Store.failException;
    }
  }

  private int[] ints(SimpleNode node, int i) {
    return support.getIntArray((SimpleNode) node.jjtGetChild(i));
  }

  private IntVar[] vars(SimpleNode node, int i) {
    return support.getVarArray((SimpleNode) node.jjtGetChild(i));
  }

  private IntVar variable(SimpleNode node, int i) {
    return support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(i));
  }

  private int integer(SimpleNode node, int i) {
    return support.getInt((ASTScalarFlatExpr) node.jjtGetChild(i));
  }

  /** jacop_reachable and jacop_dreachable: from, to, r, ns, es, base. */
  void gen_jacop_reachable(SimpleNode node, boolean directed) {
    support.pose(
        new Reachable(
            ints(node, 0),
            ints(node, 1),
            variable(node, 2),
            vars(node, 3),
            vars(node, 4),
            integer(node, 5),
            directed));
  }

  /** jacop_connected and jacop_dconnected: from, to, ns, es, base. */
  void gen_jacop_connected(SimpleNode node, boolean directed) {
    support.pose(
        new Reachable(
            ints(node, 0),
            ints(node, 1),
            null,
            vars(node, 2),
            vars(node, 3),
            integer(node, 4),
            directed));
  }

  /** jacop_dag: from, to, ns, es, base. */
  void gen_jacop_dag(SimpleNode node) {
    support.pose(
        new Dag(ints(node, 0), ints(node, 1), vars(node, 2), vars(node, 3), integer(node, 4)));
  }

  /** jacop_tree and jacop_dtree: from, to, r, ns, es, base. */
  void gen_jacop_tree(SimpleNode node, boolean directed) {
    support.poseDc(
        new Tree(
            ints(node, 0),
            ints(node, 1),
            variable(node, 2),
            vars(node, 3),
            vars(node, 4),
            integer(node, 5),
            directed));
  }

  /** jacop_path and jacop_dpath: from, to, s, t, ns, es, base. */
  void gen_jacop_path(SimpleNode node, boolean directed) {
    support.poseDc(
        new Path(
            ints(node, 0),
            ints(node, 1),
            variable(node, 2),
            variable(node, 3),
            vars(node, 4),
            vars(node, 5),
            integer(node, 6),
            directed));
  }

  /** jacop_bounded_path and jacop_bounded_dpath: from, to, w, s, t, ns, es, K, base. */
  void gen_jacop_bounded_path(SimpleNode node, boolean directed) {
    support.poseDc(
        new BoundedPath(
            ints(node, 0),
            ints(node, 1),
            ints(node, 2),
            variable(node, 3),
            variable(node, 4),
            vars(node, 5),
            vars(node, 6),
            variable(node, 7),
            integer(node, 8),
            directed));
  }

  /** jacop_steiner: from, to, w, ns, es, K, base. */
  void gen_jacop_steiner(SimpleNode node) {
    support.poseDc(
        new Steiner(
            ints(node, 0),
            ints(node, 1),
            ints(node, 2),
            null,
            vars(node, 3),
            vars(node, 4),
            variable(node, 5),
            integer(node, 6),
            false));
  }

  /** jacop_dsteiner: from, to, w, r, ns, es, K, base. */
  void gen_jacop_dsteiner(SimpleNode node) {
    support.poseDc(
        new Steiner(
            ints(node, 0),
            ints(node, 1),
            ints(node, 2),
            variable(node, 3),
            vars(node, 4),
            vars(node, 5),
            variable(node, 6),
            integer(node, 7),
            true));
  }

  /** jacop_wst: N, from, to, w, es, K; nodes 1..N. */
  void gen_jacop_wst(SimpleNode node) {
    spanningTreeNodes(node, "jacop_wst");
    support.poseDc(
        new WeightedSpanningTree(
            integer(node, 0),
            ints(node, 1),
            ints(node, 2),
            ints(node, 3),
            null,
            vars(node, 4),
            variable(node, 5),
            1,
            false));
  }

  /** jacop_dwst: N, from, to, w, r, es, K; nodes 1..N. */
  void gen_jacop_dwst(SimpleNode node) {
    spanningTreeNodes(node, "jacop_dwst");
    support.poseDc(
        new WeightedSpanningTree(
            integer(node, 0),
            ints(node, 1),
            ints(node, 2),
            ints(node, 3),
            variable(node, 4),
            vars(node, 5),
            variable(node, 6),
            1,
            true));
  }
}
