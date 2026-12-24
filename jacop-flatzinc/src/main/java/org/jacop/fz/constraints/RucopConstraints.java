/*
 * RucopConstraints.java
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.jacop.constraints.Diff2;
import org.jacop.constraints.Disjoint;
import org.jacop.constraints.DisjointConditional;
import org.jacop.constraints.ExtensionalConflictVa;
import org.jacop.constraints.ExtensionalSupportMdd;
import org.jacop.constraints.ExtensionalSupportStr;
import org.jacop.constraints.NoGood;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.diffn.DiffnDecomposed;
import org.jacop.constraints.table.SimpleTable;
import org.jacop.core.AffineView;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.SimpleNode;
import org.jacop.set.constraints.AinS;
import org.jacop.set.constraints.CardA;
import org.jacop.set.constraints.Match;
import org.jacop.set.constraints.SinA;
import org.jacop.set.constraints.XeqA;
import org.jacop.util.Mdd;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;

/**
 * The predicates {@code rucop_*}: constraints that the FlatZinc front end posts for no other
 * predicate. The tests of rucop, the port of JaCoP to Rust, run the same models with them on both
 * solvers. The comment of each method lists the arguments of its predicate.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class RucopConstraints {

  private final Support support;

  RucopConstraints(Support support) {
    this.support = support;
  }

  /** y = a * x + b as a view of x: only constraints after this one may name y. */
  void affineView(SimpleNode n) {
    String y = ((ASTScalarFlatExpr) n.jjtGetChild(0)).getIdent();
    AffineView view =
        new AffineView(
            support.store,
            y,
            var(n, 1),
            support.getInt((ASTScalarFlatExpr) n.jjtGetChild(2)),
            support.getInt((ASTScalarFlatExpr) n.jjtGetChild(3)));
    support.dictionary.replaceByView(var(n, 0), view);
  }

  private IntVar[] vars(SimpleNode n, int i) {
    return support.getVarArray((SimpleNode) n.jjtGetChild(i));
  }

  private int[] ints(SimpleNode n, int i) {
    return support.getIntArray((SimpleNode) n.jjtGetChild(i));
  }

  private int[][] rows(SimpleNode n) {
    int arity = vars(n, 0).length;
    int[] flat = ints(n, 1);
    int[][] rows = new int[flat.length / arity][arity];
    for (int i = 0; i < flat.length; i++) {
      rows[i / arity][i % arity] = flat[i];
    }
    return rows;
  }

  /** (x, values). */
  void nogood(SimpleNode n) {
    support.pose(new NoGood(vars(n, 0), ints(n, 1)));
  }

  /** (x, t). */
  void simpleTable(SimpleNode n) {
    support.pose(new SimpleTable(vars(n, 0), rows(n)));
  }

  /** (x, t). */
  void extensionalSupportStr(SimpleNode n) {
    support.pose(new ExtensionalSupportStr(vars(n, 0), rows(n)));
  }

  /** (x, t). */
  void extensionalConflictVa(SimpleNode n) {
    support.pose(new ExtensionalConflictVa(vars(n, 0), rows(n)));
  }

  /** (x, y, lx, ly). */
  void diffnDecomposed(SimpleNode n) {
    support.poseDc(new DiffnDecomposed(vars(n, 0), vars(n, 1), vars(n, 2), vars(n, 3)));
  }

  private IntVar var(SimpleNode n, int i) {
    return support.getVariable((ASTScalarFlatExpr) n.jjtGetChild(i));
  }

  /** The constraint itself (mode 0), its negation (1) or its reification (2) on argument i + 1. */
  private void poseMode(PrimitiveConstraint c, SimpleNode n, int i) {
    switch (support.getInt((ASTScalarFlatExpr) n.jjtGetChild(i))) {
      case 0 -> support.pose(c);
      case 1 -> support.pose(new Not(c));
      default -> support.pose(new Reified(c, var(n, i + 1)));
    }
  }

  private boolean strict(SimpleNode n, int i) {
    return support.getInt((ASTScalarFlatExpr) n.jjtGetChild(i)) == 1;
  }

  /** (a, set, strict, mode, b). */
  void ainS(SimpleNode n) {
    poseMode(
        new AinS(support.getSetVariable(n, 0), support.getSetLiteral(n, 1), strict(n, 2)), n, 3);
  }

  /** (set, a, strict, mode, b). */
  void sinA(SimpleNode n) {
    poseMode(
        new SinA(support.getSetLiteral(n, 0), support.getSetVariable(n, 1), strict(n, 2)), n, 3);
  }

  /** (x, a, mode, b). */
  void xeqA(SimpleNode n) {
    poseMode(new XeqA(var(n, 0), support.getSetVariable(n, 1)), n, 2);
  }

  /** (a, cardinality). */
  void cardA(SimpleNode n) {
    support.pose(new CardA(support.getSetVariable(n, 0), support.getSetLiteral(n, 1)));
  }

  /** (a, list). */
  void match(SimpleNode n) {
    support.pose(new Match(support.getSetVariable(n, 0), vars(n, 1)));
  }

  /** (x, t). */
  void mddTable(SimpleNode n) {
    support.pose(new ExtensionalSupportMdd(vars(n, 0), rows(n)));
  }

  /** (x, t): the diagram of the first half of the variables, reused for the second half. */
  void mddReuse(SimpleNode n) {
    IntVar[] x = vars(n, 0);
    int m = x.length / 2;
    Mdd mdd = new Mdd(Arrays.copyOf(x, m));
    int[] t = ints(n, 1);
    for (int i = 0; i < t.length; i += m) {
      mdd.addTuple(Arrays.copyOfRange(t, i, i + m));
    }
    mdd.reduce();
    Mdd other = mdd.reuse(Arrays.copyOfRange(x, m, 2 * m));
    support.pose(new ExtensionalSupportMdd(mdd));
    support.pose(new ExtensionalSupportMdd(other));
  }

  /** (x, states, values, d, q0, finals, directly): d[(q - 1) * values + a], values from 1. */
  void mddRegular(SimpleNode n) {
    int values = support.getInt((ASTScalarFlatExpr) n.jjtGetChild(2));
    int[] d = ints(n, 3);
    Fsm fsm = new Fsm();
    FsmState[] s = new FsmState[support.getInt((ASTScalarFlatExpr) n.jjtGetChild(1))];
    for (int i = 0; i < s.length; i++) {
      s[i] = new FsmState();
      fsm.allStates.add(s[i]);
    }
    fsm.initState = s[support.getInt((ASTScalarFlatExpr) n.jjtGetChild(4)) - 1];
    for (int f : ints(n, 5)) {
      fsm.finalStates.add(s[f - 1]);
    }
    for (int i = 0; i < s.length; i++) {
      Map<Integer, IntervalDomain> label = new HashMap<>();
      for (int a = 0; a < values; a++) {
        int q = d[i * values + a];
        if (q != 0) {
          label.computeIfAbsent(q - 1, k -> new IntervalDomain()).unionAdapt(a + 1, a + 1);
        }
      }
      for (Map.Entry<Integer, IntervalDomain> e : label.entrySet()) {
        s[i].transitions.add(new FsmTransition(e.getValue(), s[e.getKey()]));
      }
    }
    IntVar[] x = vars(n, 0);
    Mdd mdd = strict(n, 6) ? fsm.transformDirectlyIntoMdd(x) : fsm.transformIntoMdd(x);
    // the diagram may end before its last node does
    mdd.ensureSize(mdd.freePosition);
    support.pose(new ExtensionalSupportMdd(mdd));
  }

  private int number(SimpleNode n, int i) {
    return support.getInt((ASTScalarFlatExpr) n.jjtGetChild(i));
  }

  private static List<List<Integer>> pairs(int[] a) {
    List<List<Integer>> r = new ArrayList<>();
    for (int i = 0; i < a.length; i += 2) {
      r.add(List.of(a[i], a[i + 1]));
    }
    return r;
  }

  /** (o1, o2, l1, l2, profile). */
  void disjoint(SimpleNode n) {
    support.pose(new Disjoint(vars(n, 0), vars(n, 1), vars(n, 2), vars(n, 3), number(n, 4) == 1));
  }

  /** (o1, o2, l1, l2, profile). */
  void diff2(SimpleNode n) {
    support.pose(new Diff2(vars(n, 0), vars(n, 1), vars(n, 2), vars(n, 3), number(n, 4) == 1));
  }

  /** (o1, o2, l1, l2, pairs that may overlap, from 1). */
  void diff2Exclusive(SimpleNode n) {
    IntVar[][] r = new IntVar[vars(n, 0).length][];
    for (int i = 0; i < r.length; i++) {
      r[i] = new IntVar[] {vars(n, 0)[i], vars(n, 1)[i], vars(n, 2)[i], vars(n, 3)[i]};
    }
    support.pose(new Diff2(r, pairs(ints(n, 4))));
  }

  /** (o1, o2, l1, l2, pairs, conditions, profile). */
  void disjointConditional(SimpleNode n) {
    support.pose(
        new DisjointConditional(
            vars(n, 0),
            vars(n, 1),
            vars(n, 2),
            vars(n, 3),
            pairs(ints(n, 4)),
            List.of(vars(n, 5)),
            number(n, 6) == 1));
  }
}
