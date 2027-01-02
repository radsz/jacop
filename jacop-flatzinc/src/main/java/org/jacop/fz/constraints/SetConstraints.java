/*
 * SetConstraints.java This file is part of JaCoP.
 *
 * <p>JaCoP is a Java Constraint Programming solver.
 *
 * <p>Copyright (C) 2000-2026 Krzysztof Kuchcinski and Radoslaw Szymanek
 *
 * <p>This program is free software: you can redistribute it and/or modify it under the terms of the
 * GNU Affero General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * <p>This program is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY;
 * without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Affero General Public License for more details.
 *
 * <p>Notwithstanding any other provision of this License, the copyright owners of this work
 * supplement the terms of this License with terms prohibiting misrepresentation of the origin of
 * this work and requiring that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license terms is in accordance with
 * Section 7 of GNU Affero General Public License version 3.
 *
 * <p>You should have received a copy of the GNU Affero General Public License along with this
 * program. If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.fz.constraints;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import org.jacop.constraints.Implies;
import org.jacop.constraints.In;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.XeqY;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.set.constraints.AdiffBeqC;
import org.jacop.set.constraints.AdisjointB;
import org.jacop.set.constraints.AeqB;
import org.jacop.set.constraints.AinB;
import org.jacop.set.constraints.AintersectBeqC;
import org.jacop.set.constraints.AleB;
import org.jacop.set.constraints.AllDisjoint;
import org.jacop.set.constraints.AltB;
import org.jacop.set.constraints.AunionBeqC;
import org.jacop.set.constraints.CardAeqX;
import org.jacop.set.constraints.ChannelBoolSet;
import org.jacop.set.constraints.ChannelIntSet;
import org.jacop.set.constraints.EinA;
import org.jacop.set.constraints.PartitionSet;
import org.jacop.set.constraints.SumWeightedSet;
import org.jacop.set.constraints.XinA;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetVar;

/**
 * Generation of set constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class SetConstraints implements ParserTreeConstants {

  final Support support;
  final Store store;

  public SetConstraints(Support support) {
    this.support = support;
    this.store = support.store;
  }

  void gen_set_card(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    IntVar v2 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));

    if (v2.singleton() && support.options.proof() == null) {
      // under --proof a constraint: the proof model states the set as declared, and a cardinality
      // that propagation fixed would otherwise narrow it without a reason
      v1.domain.inCardinality(store.level, v1, v2.min(), v2.max());

      if (support.options.debug()) {
        FzConsole.println("% Cardinality of set " + v1 + " = " + v2);
      }

    } else {
      support.pose(new CardAeqX(v1, v2));
    }
  }

  /** The most elements of the lub for which jacop_sum_set gives every element a weight. */
  static final int SUM_SET_ELEMENTS = 1 << 20;

  /**
   * Posts sum_set: total is the sum of weights[j] over the j with values[j] in selected. The
   * weights are non-negative. SumWeightedSet takes one weight per element of the upper bound of
   * selected, so elements that are not among the values weigh 0.
   */
  void gen_jacop_sum_set(SimpleNode node) {
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    int[] weights = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    SetVar selected = support.getSetVariable(node, 2);
    IntVar total = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    Map<Integer, Integer> weightOf = new HashMap<>();
    for (int j = 0; j < values.length; j++) {
      weightOf.merge(values[j], weights[j], Math::addExact);
    }
    if (selected.domain.lub().getSize() > SUM_SET_ELEMENTS) {
      // the elements without a weight add nothing, and a constant set may hold a billion of them:
      // the sum is taken over the elements of selected that have a weight
      IntDomain weighted = new IntervalDomain();
      for (int v : values) {
        weighted.unionAdapt(v, v);
      }
      SetVar part =
          new SetVar(
              store,
              new BoundSetDomain(
                  // under --proof from no element in: the constraint puts them in with reasons
                  support.options.proof() != null
                      ? new IntervalDomain()
                      : selected.domain.glb().intersect(weighted),
                  declaredLub(selected).intersect(weighted)));
      support.pose(
          new AintersectBeqC(
              selected, new SetVar(store, new BoundSetDomain(weighted, weighted)), part));
      selected = part;
    }
    int[] lub = selected.domain.lub().toIntArray();
    int[] lubWeights = new int[lub.length];
    for (int i = 0; i < lub.length; i++) {
      lubWeights[i] = weightOf.getOrDefault(lub[i], 0);
    }

    support.pose(new SumWeightedSet(selected, lubWeights, total));
  }

  void gen_set_diff(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    SetVar v3 = support.getSetVariable(node, 2);

    support.pose(new AdiffBeqC(v1, v2, v3));
  }

  void gen_set_eq(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new AeqB(v1, v2);
    support.pose(c);
  }

  void gen_set_eq_reif(SimpleNode node) {

    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    PrimitiveConstraint c = new AeqB(v1, v2);
    support.pose(new Reified(c, v3));
  }

  void gen_set_in(SimpleNode node) {
    PrimitiveConstraint c = createSetInConstraint(node);
    if (c != null) {
      support.pose(c);
    }
  }

  void gen_set_in_reif(SimpleNode node) {
    PrimitiveConstraint c = createSetInConstraint(node);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (v3.singleton(1)) {
      support.pose(c);
    } else if (v3.singleton(0)) {
      support.pose(new Not(c));
    } else {
      support.pose(new Reified(c, v3));
    }
  }

  void gen_set_in_imp(SimpleNode node) {
    PrimitiveConstraint c = createSetInConstraint(node);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    support.pose(new Implies(v3, c));
  }

  private PrimitiveConstraint createSetInConstraint(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    SimpleNode v1Type = (SimpleNode) node.jjtGetChild(1);
    if (v1Type.getId() == JJTSETLITERAL) {
      IntDomain d = support.getSetLiteral(node, 1);
      IntVar v1 = support.getVariable(p1);
      // For non-reified case, directly constrain domain
      if (node.jjtGetNumChildren() == 2) {
        v1.domain.in(store.level, v1, d);
        return null;
      }
      return new In(v1, d);
    } else {
      SetVar v2 = support.getSetVariable(node, 1);
      if (p1.getType() == 0) { // p1 int
        int i1 = support.getInt(p1);
        return new EinA(i1, v2);
      } else { // p1 var
        IntVar v1 = support.getVariable(p1);
        return new XinA(v1, v2);
      }
    }
  }

  void gen_set_intersect(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    SetVar v3 = support.getSetVariable(node, 2);

    support.pose(new AintersectBeqC(v1, v2, v3));
  }

  void gen_set_le(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    support.pose(new AleB(v1, v2));
  }

  void gen_set_le_reif(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    support.pose(new Reified(new AleB(v1, v2), v3));
  }

  void gen_set_lt(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    support.pose(new AltB(v1, v2));
  }

  void gen_set_lt_reif(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    support.pose(new Reified(new AltB(v1, v2), v3));
  }

  void gen_set_ne(SimpleNode node) {

    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new Not(new AeqB(v1, v2));
    support.pose(c);
  }

  void gen_set_ne_reif(SimpleNode node) {

    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    PrimitiveConstraint c = new Not(new AeqB(v1, v2));
    support.pose(new Reified(c, v3));
  }

  void gen_set_subset(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new AinB(v1, v2);
    support.pose(c);
  }

  void gen_set_subset_reif(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new AinB(v1, v2);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    support.pose(new Reified(c, v3));
  }

  // the least upper bound of a set as the proof model states it: under --proof, as it was when
  // the set was mirrored, so that a helper set made over it does not carry the propagation since
  private IntDomain declaredLub(SetVar v) {
    if (support.options.proof() != null && v.lcgMirror() != null) {
      return v.lcgMirror().rootLub();
    }
    return v.domain.lub();
  }

  void gen_set_symdiff(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    SetVar v3 = support.getSetVariable(node, 2);

    // v1 \ v2 and v2 \ v1 may hold elements of a constant set beyond JaCoP's range
    SetVar t1 = new SetVar(store, new BoundSetDomain(new IntervalDomain(), declaredLub(v1)));
    SetVar t2 = new SetVar(store, new BoundSetDomain(new IntervalDomain(), declaredLub(v2)));

    support.pose(new AdiffBeqC(v1, v2, t1));

    support.pose(new AdiffBeqC(v2, v1, t2));

    support.pose(new AunionBeqC(t1, t2, v3));
  }

  void gen_set_union(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);
    SetVar v3 = support.getSetVariable(node, 2);

    support.pose(new AunionBeqC(v1, v2, v3));
  }

  void gen_int_set_channel(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    SetVar[] s = support.getSetVarArray((SimpleNode) node.jjtGetChild(1));
    int offInt = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int offSet = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    support.pose(new ChannelIntSet(x, s, offInt, offSet));
  }

  void gen_link_set_to_booleans(SimpleNode node) {
    SetVar s = support.getSetVariable(node, 0);
    IntVar[] b = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    // ChannelBoolSet takes each variable once; a repeated one gets a copy equal to it
    Set<IntVar> seen = new HashSet<>();
    IntVar[] bs = b.clone();
    for (int i = 0; i < bs.length; i++) {
      if (!bs[i].singleton() && !seen.add(bs[i])) {
        IntVar copy = new IntVar(store, 0, 1);
        support.pose(new XeqY(b[i], copy));
        bs[i] = copy;
      }
    }
    support.pose(new ChannelBoolSet(bs, s, offset));
  }

  /** The most elements of the upper bounds for which all_disjoint is posed as AllDisjoint. */
  static final int ALL_DISJOINT_ELEMENTS = 1 << 20;

  void gen_all_disjoint(SimpleNode node) {
    SetVar[] s = support.getSetVarArray((SimpleNode) node.jjtGetChild(0));

    // AllDisjoint gives every element of the upper bounds a dual variable; a constant set may hold
    // a billion elements, so wide sets are kept apart pairwise instead
    IntDomain all = new IntervalDomain();
    for (SetVar v : s) {
      all = all.union(v.domain.lub());
    }
    if (all.getSize() > ALL_DISJOINT_ELEMENTS) {
      for (int i = 0; i < s.length; i++) {
        for (int j = i + 1; j < s.length; j++) {
          support.pose(new AdisjointB(s[i], s[j]));
        }
      }
      return;
    }
    support.pose(new AllDisjoint(s));
  }

  void gen_partition_set(SimpleNode node) {
    SetVar[] s = support.getSetVarArray((SimpleNode) node.jjtGetChild(0));
    IntDomain u = support.getSetLiteral(node, 1);

    // no set: their union is empty, so only an empty universe is partitioned
    if (s.length == 0) {
      if (!u.isEmpty()) {
        throw Store.failException;
      }
      return;
    }

    support.pose(new PartitionSet(s, u));
  }

  // set_superset(x, y) means x is a superset of y, i.e. y is a subset of x
  void gen_set_superset(SimpleNode node) {

    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new AinB(v2, v1);
    support.pose(c);
  }

  // set_superset_reif(x, y, r) means r <-> (y is a subset of x)
  void gen_set_superset_reif(SimpleNode node) {

    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    PrimitiveConstraint c = new AinB(v2, v1);
    IntVar v3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    support.pose(new Reified(c, v3));
  }
}
