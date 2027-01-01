/*
 * ConstraintFncs.java This file is part of JaCoP.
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

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.SimpleNode;

/** Registry of constraint generation functions for flatzinc. */
public final class ConstraintFncs {

  final BoolConstraints bc;
  final ComparisonConstraints cc;
  final LinearConstraints lc;
  final OperationConstraints oc;
  final ElementConstraints ec;
  final GlobalConstraints gc;
  final GraphConstraints graph;
  final RestartConstraints rc;
  final SetConstraints sc;
  final FloatComparisonConstraints fcc;
  final FloatLinearConstraints flc;
  final FloatOperationConstraints foc;

  private final Support support;

  /**
   * Constructs the constraint functions registry.
   *
   * @param support the support object for constraint generation
   */
  public ConstraintFncs(Support support) {

    this.support = support;
    bc = new BoolConstraints(support);
    cc = new ComparisonConstraints(support);
    lc = new LinearConstraints(support);
    oc = new OperationConstraints(support);
    ec = new ElementConstraints(support);
    gc = new GlobalConstraints(support);
    sc = new SetConstraints(support);
    fcc = new FloatComparisonConstraints(support);
    flc = new FloatLinearConstraints(support);
    foc = new FloatOperationConstraints(support);
    graph = new GraphConstraints(support);
    rc = new RestartConstraints(support);
  }

  // Boolean constraints
  /** Handles the array_bool_and FlatZinc constraint. */
  public void array_bool_and(SimpleNode n) {
    bc.gen_array_bool_and(n);
  }

  /** Handles the array_bool_and_imp FlatZinc constraint. */
  public void array_bool_and_imp(SimpleNode n) {
    bc.gen_array_bool_and_imp(n);
  }

  /** Handles the array_bool_or FlatZinc constraint. */
  public void array_bool_or(SimpleNode n) {
    bc.gen_array_bool_or(n);
  }

  /** Handles the array_bool_or_imp FlatZinc constraint. */
  public void array_bool_or_imp(SimpleNode n) {
    bc.gen_array_bool_or_imp(n);
  }

  /** Handles the array_bool_xor FlatZinc constraint. */
  public void array_bool_xor(SimpleNode n) {
    bc.gen_array_bool_xor(n);
  }

  /** Handles the array_bool_xor_imp FlatZinc constraint. */
  public void array_bool_xor_imp(SimpleNode n) {
    bc.gen_array_bool_xor_imp(n);
  }

  /** Handles the bool_and FlatZinc constraint. */
  public void bool_and(SimpleNode n) {
    bc.gen_bool_and(n);
  }

  /** Handles the bool_and_imp FlatZinc constraint. */
  public void bool_and_imp(SimpleNode n) {
    bc.gen_bool_and_imp(n);
  }

  /** Handles the bool_not FlatZinc constraint. */
  public void bool_not(SimpleNode n) {
    bc.gen_bool_not(n);
  }

  /** Handles the bool_or FlatZinc constraint. */
  public void bool_or(SimpleNode n) {
    bc.gen_bool_or(n);
  }

  /** Handles the bool_or_imp FlatZinc constraint. */
  public void bool_or_imp(SimpleNode n) {
    bc.gen_bool_or_imp(n);
  }

  /** Handles the bool_xor FlatZinc constraint. */
  public void bool_xor(SimpleNode n) {
    bc.gen_bool_xor(n);
  }

  /** Handles the bool_xor_imp FlatZinc constraint. */
  public void bool_xor_imp(SimpleNode n) {
    bc.gen_bool_xor_imp(n);
  }

  /** Handles the bool_clause FlatZinc constraint. */
  public void bool_clause(SimpleNode n) {
    bc.gen_bool_clause(n);
  }

  /** Handles the bool_clause_reif FlatZinc constraint. */
  public void bool_clause_reif(SimpleNode n) {
    bc.gen_bool_clause_reif(n);
  }

  /** Handles the bool_clause_imp FlatZinc constraint. */
  public void bool_clause_imp(SimpleNode n) {
    bc.gen_bool_clause_imp(n);
  }

  /** Handles the bool2int FlatZinc constraint. */
  public void bool2int(SimpleNode n) {
    bc.gen_bool2int(n);
  }

  // Comparisons boolean and int
  /** Handles the bool_eq FlatZinc constraint. */
  public void bool_eq(SimpleNode n) {
    cc.gen_bool_eq(n);
  }

  /** Handles the bool_eq_reif FlatZinc constraint. */
  public void bool_eq_reif(SimpleNode n) {
    cc.gen_bool_eq_reif(n);
  }

  /** Handles the bool_eq_imp FlatZinc constraint. */
  public void bool_eq_imp(SimpleNode n) {
    cc.gen_bool_eq_imp(n);
  }

  /** Handles the bool_ne FlatZinc constraint. */
  public void bool_ne(SimpleNode n) {
    cc.gen_bool_ne(n);
  }

  /** Handles the bool_ne_reif FlatZinc constraint. */
  public void bool_ne_reif(SimpleNode n) {
    cc.gen_bool_ne_reif(n);
  }

  /** Handles the bool_ne_imp FlatZinc constraint. */
  public void bool_ne_imp(SimpleNode n) {
    cc.gen_bool_ne_imp(n);
  }

  /** Handles the bool_le FlatZinc constraint. */
  public void bool_le(SimpleNode n) {
    cc.gen_bool_le(n);
  }

  /** Handles the bool_le_reif FlatZinc constraint. */
  public void bool_le_reif(SimpleNode n) {
    cc.gen_bool_le_reif(n);
  }

  /** Handles the bool_le_imp FlatZinc constraint. */
  public void bool_le_imp(SimpleNode n) {
    cc.gen_bool_le_imp(n);
  }

  /** Handles the bool_lt FlatZinc constraint. */
  public void bool_lt(SimpleNode n) {
    cc.gen_bool_lt(n);
  }

  /** Handles the bool_lt_reif FlatZinc constraint. */
  public void bool_lt_reif(SimpleNode n) {
    cc.gen_bool_lt_reif(n);
  }

  /** Handles the bool_lt_imp FlatZinc constraint. */
  public void bool_lt_imp(SimpleNode n) {
    cc.gen_bool_lt_imp(n);
  }

  /** Handles the bool_gt_imp FlatZinc constraint. */
  public void bool_gt_imp(SimpleNode n) {
    cc.gen_bool_gt_imp(n);
  }

  /** Handles the bool_ge_imp FlatZinc constraint. */
  public void bool_ge_imp(SimpleNode n) {
    cc.gen_bool_ge_imp(n);
  }

  /** Handles the int_eq FlatZinc constraint. */
  public void int_eq(SimpleNode n) {
    cc.gen_int_eq(n);
  }

  /** Handles the int_eq_reif FlatZinc constraint. */
  public void int_eq_reif(SimpleNode n) {
    cc.gen_int_eq_reif(n);
  }

  /** Handles the int_eq_imp FlatZinc constraint. */
  public void int_eq_imp(SimpleNode n) {
    cc.gen_int_eq_imp(n);
  }

  /** Handles the int_ne FlatZinc constraint. */
  public void int_ne(SimpleNode n) {
    cc.gen_int_ne(n);
  }

  /** Handles the int_ne_reif FlatZinc constraint. */
  public void int_ne_reif(SimpleNode n) {
    cc.gen_int_ne_reif(n);
  }

  /** Handles the int_ne_imp FlatZinc constraint. */
  public void int_ne_imp(SimpleNode n) {
    cc.gen_int_ne_imp(n);
  }

  /** Handles the int_le FlatZinc constraint. */
  public void int_le(SimpleNode n) {
    cc.gen_int_le(n);
  }

  /** Handles the int_le_reif FlatZinc constraint. */
  public void int_le_reif(SimpleNode n) {
    cc.gen_int_le_reif(n);
  }

  /** Handles the int_le_imp FlatZinc constraint. */
  public void int_le_imp(SimpleNode n) {
    cc.gen_int_le_imp(n);
  }

  /** Handles the int_lt FlatZinc constraint. */
  public void int_lt(SimpleNode n) {
    cc.gen_int_lt(n);
  }

  /** Handles the int_lt_reif FlatZinc constraint. */
  public void int_lt_reif(SimpleNode n) {
    cc.gen_int_lt_reif(n);
  }

  /** Handles the int_lt_imp FlatZinc constraint. */
  public void int_lt_imp(SimpleNode n) {
    cc.gen_int_lt_imp(n);
  }

  /** Handles the int_gt_imp FlatZinc constraint. */
  public void int_gt_imp(SimpleNode n) {
    cc.gen_int_gt_imp(n);
  }

  /** Handles the int_ge_imp FlatZinc constraint. */
  public void int_ge_imp(SimpleNode n) {
    cc.gen_int_ge_imp(n);
  }

  // Linear bool and int constraints
  /** Handles the bool_lin_eq FlatZinc constraint. */
  public void bool_lin_eq(SimpleNode n) {
    lc.gen_bool_lin_eq(n);
  }

  /** Handles the bool_lin_eq_reif FlatZinc constraint. */
  public void bool_lin_eq_reif(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("==", n, true);
    } else {
      lc.gen_int_lin_eq_reif(n);
    }
  }

  /** Handles the bool_lin_ne FlatZinc constraint. */
  public void bool_lin_ne(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("!=", n, false);
    } else {
      lc.gen_int_lin_ne(n);
    }
  }

  /** Handles the bool_lin_ne_reif FlatZinc constraint. */
  public void bool_lin_ne_reif(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("!=", n, true);
    } else {
      lc.gen_int_lin_ne_reif(n);
    }
  }

  /** Handles the bool_lin_lt FlatZinc constraint. */
  public void bool_lin_lt(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("<", n, false);
    } else {
      lc.gen_int_lin_lt(n);
    }
  }

  /** Handles the bool_lin_lt_reif FlatZinc constraint. */
  public void bool_lin_lt_reif(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("<", n, true);
    } else {
      lc.gen_int_lin_lt_reif(n);
    }
  }

  /** Handles the bool_lin_le FlatZinc constraint. */
  public void bool_lin_le(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("<=", n, false);
    } else {
      lc.gen_int_lin_le(n);
    }
  }

  /** Handles the bool_lin_le_reif FlatZinc constraint. */
  public void bool_lin_le_reif(SimpleNode n) {
    if (lc.boolLinVariableRhs(n)) {
      lc.gen_bool_lin_variable_rhs("<=", n, true);
    } else {
      lc.gen_int_lin_le_reif(n);
    }
  }

  /** Handles the int_lin_eq FlatZinc constraint. */
  public void int_lin_eq(SimpleNode n) {
    lc.gen_int_lin_eq(n);
  }

  /** Handles the int_lin_eq_reif FlatZinc constraint. */
  public void int_lin_eq_reif(SimpleNode n) {
    lc.gen_int_lin_eq_reif(n);
  }

  /** Handles the int_lin_eq_imp FlatZinc constraint. */
  public void int_lin_eq_imp(SimpleNode n) {
    lc.gen_int_lin_eq_imp(n);
  }

  /** Handles the int_lin_ne FlatZinc constraint. */
  public void int_lin_ne(SimpleNode n) {
    lc.gen_int_lin_ne(n);
  }

  /** Handles the int_lin_ne_reif FlatZinc constraint. */
  public void int_lin_ne_reif(SimpleNode n) {
    lc.gen_int_lin_ne_reif(n);
  }

  /** Handles the int_lin_ne_imp FlatZinc constraint. */
  public void int_lin_ne_imp(SimpleNode n) {
    lc.gen_int_lin_ne_imp(n);
  }

  /** Handles the int_lin_lt FlatZinc constraint. */
  public void int_lin_lt(SimpleNode n) {
    lc.gen_int_lin_lt(n);
  }

  /** Handles the int_lin_lt_reif FlatZinc constraint. */
  public void int_lin_lt_reif(SimpleNode n) {
    lc.gen_int_lin_lt_reif(n);
  }

  /** Handles the int_lin_lt_imp FlatZinc constraint. */
  public void int_lin_lt_imp(SimpleNode n) {
    lc.gen_int_lin_lt_imp(n);
  }

  /** Handles the int_lin_le FlatZinc constraint. */
  public void int_lin_le(SimpleNode n) {
    lc.gen_int_lin_le(n);
  }

  /** Handles the int_lin_le_reif FlatZinc constraint. */
  public void int_lin_le_reif(SimpleNode n) {
    lc.gen_int_lin_le_reif(n);
  }

  /** Handles the int_lin_le_imp FlatZinc constraint. */
  public void int_lin_le_imp(SimpleNode n) {
    lc.gen_int_lin_le_imp(n);
  }

  /** Handles the int_lin_gt_imp FlatZinc constraint. */
  public void int_lin_gt_imp(SimpleNode n) {
    lc.gen_int_lin_gt_imp(n);
  }

  /** Handles the int_lin_ge_imp FlatZinc constraint. */
  public void int_lin_ge_imp(SimpleNode n) {
    lc.gen_int_lin_ge_imp(n);
  }

  // Diverse int operations
  /** Handles the int_min FlatZinc constraint. */
  public void int_min(SimpleNode n) {
    oc.gen_int_min(n);
  }

  /** Handles the int_max FlatZinc constraint. */
  public void int_max(SimpleNode n) {
    oc.gen_int_max(n);
  }

  /** Handles the int_mod FlatZinc constraint. */
  public void int_mod(SimpleNode n) {
    oc.gen_int_mod(n);
  }

  /** Handles the int_div FlatZinc constraint. */
  public void int_div(SimpleNode n) {
    oc.gen_int_div(n);
  }

  /** Handles the int_abs FlatZinc constraint. */
  public void int_abs(SimpleNode n) {
    oc.gen_int_abs(n);
  }

  /** Handles the int_times FlatZinc constraint. */
  public void int_times(SimpleNode n) {
    oc.gen_int_times(n);
  }

  /** Handles the int_plus FlatZinc constraint. */
  public void int_plus(SimpleNode n) {
    oc.gen_int_plus(n);
  }

  /** Handles the int_pow FlatZinc constraint. */
  public void int_pow(SimpleNode n) {
    oc.gen_int_pow(n);
  }

  /** Handles the int2float FlatZinc constraint. */
  public void int2float(SimpleNode n) {
    oc.gen_int2float(n);
  }

  // Element int, boolean, set and float constraints
  /** Handles the array_bool_element FlatZinc constraint. */
  public void array_bool_element(SimpleNode n) {
    ec.gen_array_bool_element(n);
  }

  /** Handles the array_var_bool_element FlatZinc constraint. */
  public void array_var_bool_element(SimpleNode n) {
    ec.gen_array_var_int_element(n);
  }

  /** Handles the array_int_element FlatZinc constraint. */
  public void array_int_element(SimpleNode n) {
    ec.gen_array_int_element(n);
  }

  /** Handles the array_var_int_element FlatZinc constraint. */
  public void array_var_int_element(SimpleNode n) {
    ec.gen_array_var_int_element(n);
  }

  /** Handles the array_set_element FlatZinc constraint. */
  public void array_set_element(SimpleNode n) {
    ec.gen_array_set_element(n);
  }

  /** Handles the array_var_set_element FlatZinc constraint. */
  public void array_var_set_element(SimpleNode n) {
    ec.gen_array_var_set_element(n);
  }

  /** Handles the array_float_element FlatZinc constraint. */
  public void array_float_element(SimpleNode n) {
    ec.gen_array_float_element(n);
  }

  /** Handles the array_var_float_element FlatZinc constraint. */
  public void array_var_float_element(SimpleNode n) {
    ec.gen_array_var_float_element(n);
  }

  // Global constraints
  /** Handles the jacop_cumulative FlatZinc constraint. */
  public void jacop_cumulative(SimpleNode n) {
    gc.gen_jacop_cumulative(n);
  }

  /** Handles the jacop_circuit FlatZinc constraint. */
  public void jacop_circuit(SimpleNode n) {
    gc.gen_jacop_circuit(n);
  }

  /** Handles the jacop_circuit_offset FlatZinc constraint. */
  public void jacop_circuit_offset(SimpleNode n) {
    gc.gen_jacop_circuit_offset(n);
  }

  /** Handles the jacop_subcircuit FlatZinc constraint. */
  public void jacop_subcircuit(SimpleNode n) {
    gc.gen_jacop_subcircuit(n);
  }

  /** Handles the jacop_subcircuit_cost FlatZinc constraint. */
  public void jacop_subcircuit_cost(SimpleNode n) {
    gc.gen_jacop_subcircuit_cost(n);
  }

  /** Handles the jacop_weighted_subcircuits FlatZinc constraint. */
  public void jacop_weighted_subcircuits(SimpleNode n) {
    gc.gen_jacop_weighted_subcircuits(n);
  }

  /** Handles the jacop_alldiff FlatZinc constraint. */
  public void jacop_alldiff(SimpleNode n) {
    gc.gen_jacop_alldiff(n);
  }

  /** Handles the jacop_softalldiff FlatZinc constraint. */
  public void jacop_softalldiff(SimpleNode n) {
    gc.gen_jacop_softalldiff(n);
  }

  /** Handles the jacop_softgcc FlatZinc constraint. */
  public void jacop_softgcc(SimpleNode n) {
    gc.gen_jacop_softgcc(n);
  }

  /** Handles the jacop_softgcc_var FlatZinc constraint. */
  public void jacop_softgcc_var(SimpleNode n) {
    gc.gen_jacop_softgcc_var(n);
  }

  /** Handles the jacop_same FlatZinc constraint. */
  public void jacop_same(SimpleNode n) {
    gc.gen_jacop_same(n, false);
  }

  /** Handles the jacop_used_by FlatZinc constraint. */
  public void jacop_used_by(SimpleNode n) {
    gc.gen_jacop_same(n, true);
  }

  /** Handles the jacop_symmetric_gcc FlatZinc constraint. */
  public void jacop_symmetric_gcc(SimpleNode n) {
    gc.gen_jacop_symmetric_gcc(n);
  }

  /** Handles the jacop_cardinality_matrix FlatZinc constraint. */
  public void jacop_cardinality_matrix(SimpleNode n) {
    gc.gen_jacop_cardinality_matrix(n);
  }

  /** Handles the jacop_stocking_cost FlatZinc constraint. */
  public void jacop_stocking_cost(SimpleNode n) {
    gc.gen_jacop_stocking_cost(n);
  }

  /** Handles the jacop_alldistinct FlatZinc constraint. */
  public void jacop_alldistinct(SimpleNode n) {
    gc.gen_jacop_alldistinct(n);
  }

  /** Handles the jacop_alldifferent_except_0 FlatZinc constraint. */
  public void jacop_alldifferent_except_0(SimpleNode n) {
    gc.gen_jacop_alldifferent_except_0(n);
  }

  /** Handles the jacop_alldifferent_except FlatZinc constraint. */
  public void jacop_alldifferent_except(SimpleNode n) {
    gc.gen_jacop_alldifferent_except(n);
  }

  /** Handles the jacop_among_var FlatZinc constraint. */
  public void jacop_among_var(SimpleNode n) {
    gc.gen_jacop_among_var(n);
  }

  /** Handles the jacop_among FlatZinc constraint. */
  public void jacop_among(SimpleNode n) {
    gc.gen_jacop_among(n);
  }

  /** Handles the jacop_gcc FlatZinc constraint. */
  public void jacop_gcc(SimpleNode n) {
    gc.gen_jacop_gcc(n);
  }

  /** Handles the jacop_global_cardinality_closed FlatZinc constraint. */
  public void jacop_global_cardinality_closed(SimpleNode n) {
    gc.gen_jacop_global_cardinality_closed(n);
  }

  /** Handles the jacop_global_cardinality_low_up_closed FlatZinc constraint. */
  public void jacop_global_cardinality_low_up_closed(SimpleNode n) {
    gc.gen_jacop_global_cardinality_low_up_closed(n);
  }

  /** Handles the jacop_diff2_strict FlatZinc constraint. */
  public void jacop_diff2_strict(SimpleNode n) {
    if (diffnByPairs(n)) {
      return;
    }
    gc.gen_jacop_diff2_strict(n);
  }

  // under LCG fixed search, a diffn of at most this many rectangles (org.jacop.fz.diffnPairs) is
  // posted as the pairwise disjunctions of the MiniZinc library instead of Diffn (0 = never)
  private static final int DIFFN_PAIRS = 30;

  // and only when the rectangles fill at most this share of the box they can lie in
  // (org.jacop.fz.diffnPairsDensity)
  private static final double DIFFN_PAIRS_DENSITY =
      Double.parseDouble(System.getProperty("org.jacop.fz.diffnPairsDensity", "0.05"));

  /**
   * Posts a diffn of few rectangles under LCG fixed search as the decomposition of the MiniZinc
   * library: for each pair of rectangles, one of the four ways to lie apart (left, right, below,
   * above), each a half-reified linear relation on a Boolean of its own, and the clause of the four
   * Booleans. Learning then works on which way two rectangles lie apart. On the cargo stockyards of
   * the MiniZinc Challenge 2017 (21 piles) LCG under the annotation stayed at its first solution
   * with Diffn: challenge02 at 10,063 after 240 s, as Gecode and Choco (fd) without learning, while
   * Chuffed and the decomposition reach 5,699 in under a second. Diffn's explanations of its
   * failures take about 67 bounds, the bounds of most piles.
   *
   * @param n the constraint's node
   * @return true if the decomposition was posted
   */
  private boolean diffnByPairs(SimpleNode n) {
    int most = Integer.getInteger("org.jacop.fz.diffnPairs", DIFFN_PAIRS);
    if (most <= 0
        || !support.options.lcg()
        || support.options.freeSearch()
        || support.options.proof() != null) {
      return false;
    }
    IntVar[][] origin = {
      support.getVarArray((SimpleNode) n.jjtGetChild(0)),
      support.getVarArray((SimpleNode) n.jjtGetChild(1))
    };
    IntVar[][] length = {
      support.getVarArray((SimpleNode) n.jjtGetChild(2)),
      support.getVarArray((SimpleNode) n.jjtGetChild(3))
    };
    int count = origin[0].length;
    if (count < 2 || count > most) {
      return false;
    }
    // Diffn takes the lengths as non-negative (it removes negative values when imposed), while
    // the pairs would let a rectangle of negative length lie apart: Diffn keeps its meaning (the
    // library routes negative lengths to its own decomposition, never to jacop_diff2_strict)
    for (IntVar[] ls : length) {
      for (IntVar l : ls) {
        if (l.min() < 0) {
          return false;
        }
      }
    }
    double density = diffnDensity(origin, length);
    if (support.options.debug()) {
      System.out.println("% diffn: " + count + " rectangles, density " + density);
    }
    // sparse placements only: on pillars-and-planks (MZNC 2020, density 0.375 to 0.6) Diffn proves
    // p-d12 in 7 s, the pairs not in 240 s; the cargo stockyards have densities 0.003 to 0.02
    if (density > DIFFN_PAIRS_DENSITY) {
      return false;
    }
    // origin[d][a] + length[d][a] - origin[d][b] <= 0 for each pair and way, unless decided
    List<List<Apart>> pairs = new ArrayList<>();
    for (int i = 0; i < count; i++) {
      for (int j = i + 1; j < count; j++) {
        List<Apart> ways = new ArrayList<>(4);
        boolean apart = false;
        for (int d = 0; d < 2 && !apart; d++) {
          for (int w = 0; w < 2 && !apart; w++) {
            int a = w == 0 ? i : j;
            int b = w == 0 ? j : i;
            Apart way = Apart.of(origin[d][a], length[d][a], origin[d][b]);
            if (way.vars.length == 0) {
              apart = way.rhs >= 0;
            } else {
              ways.add(way);
            }
          }
        }
        if (apart) {
          continue;
        }
        if (ways.isEmpty()) {
          // two rectangles that overlap whatever the values: Diffn fails at once
          return false;
        }
        pairs.add(ways);
      }
    }
    IntVar[] none = new IntVar[0];
    for (List<Apart> ways : pairs) {
      IntVar[] literals = new IntVar[ways.size()];
      for (int k = 0; k < literals.length; k++) {
        Apart way = ways.get(k);
        literals[k] = new BooleanVar(support.store);
        poseLinearImplied(Support.LE, way.weights, way.vars, way.rhs, literals[k]);
      }
      poseClause(literals, none);
    }
    return true;
  }

  /** The least area of the rectangles over the area of the box their origins and lengths allow. */
  private static double diffnDensity(IntVar[][] origin, IntVar[][] length) {
    double area = 0;
    for (int i = 0; i < origin[0].length; i++) {
      area += (double) Math.max(0, length[0][i].min()) * Math.max(0, length[1][i].min());
    }
    double box = 1;
    for (int d = 0; d < 2; d++) {
      long low = Long.MAX_VALUE;
      long high = Long.MIN_VALUE;
      for (int i = 0; i < origin[d].length; i++) {
        low = Math.min(low, origin[d][i].min());
        high = Math.max(high, (long) origin[d][i].max() + length[d][i].max());
      }
      box *= (double) Math.max(1, high - low);
    }
    return area / box;
  }

  /** The relation sum(weights * vars) <= rhs of one way two rectangles lie apart. */
  private static final class Apart {
    final int[] weights;
    final IntVar[] vars;
    final int rhs;

    private Apart(int[] weights, IntVar[] vars, int rhs) {
      this.weights = weights;
      this.vars = vars;
      this.rhs = rhs;
    }

    // origin + length - other <= 0, with the fixed terms in the right-hand side and a variable
    // that occurs twice merged
    static Apart of(IntVar origin, IntVar length, IntVar other) {
      IntVar[] terms = {origin, length, other};
      int[] signs = {1, 1, -1};
      Map<IntVar, Integer> weight = new LinkedHashMap<>();
      long rhs = 0;
      for (int t = 0; t < 3; t++) {
        if (terms[t].singleton()) {
          rhs -= (long) signs[t] * terms[t].value();
        } else {
          weight.merge(terms[t], signs[t], Integer::sum);
        }
      }
      weight.values().removeIf(w -> w == 0);
      int[] w = new int[weight.size()];
      IntVar[] x = new IntVar[weight.size()];
      int k = 0;
      for (Map.Entry<IntVar, Integer> e : weight.entrySet()) {
        x[k] = e.getKey();
        w[k++] = e.getValue();
      }
      return new Apart(w, x, Math.clamp(rhs, Integer.MIN_VALUE, Integer.MAX_VALUE));
    }
  }

  /** Handles the jacop_diffn_k FlatZinc constraint. */
  public void jacop_diffn_k(SimpleNode n) {
    gc.gen_jacop_diffn_k(n);
  }

  /** Handles the jacop_diff2 FlatZinc constraint. */
  public void jacop_diff2(SimpleNode n) {
    gc.gen_jacop_diff2(n);
  }

  /** Handles the jacop_list_diff2 FlatZinc constraint. */
  public void jacop_list_diff2(SimpleNode n) {
    gc.gen_jacop_list_diff2(n);
  }

  /** Poses the axis projections of the diffn constraints read, see GlobalConstraints. */
  public void poseDiffnProjections() {
    gc.poseDiffnProjections();
  }

  /** Poses the jacop_count constraints collected while the model was read. */
  public void poseCounts() {
    gc.poseCounts();
  }

  /** Handles the jacop_count FlatZinc constraint. */
  public void jacop_count(SimpleNode n) {
    gc.gen_jacop_count(n);
  }

  /** Handles the jacop_count_reif FlatZinc constraint. */
  public void jacop_count_reif(SimpleNode n) {
    gc.gen_jacop_count_reif(n);
  }

  /** Handles the jacop_count_var FlatZinc constraint. */
  public void jacop_count_var(SimpleNode n) {
    gc.gen_jacop_count_var(n);
  }

  /** Handles the jacop_count_var_le FlatZinc constraint. */
  public void jacop_count_var_le(SimpleNode n) {
    gc.gen_jacop_count_var_le(n);
  }

  /** Handles the jacop_count_var_ge FlatZinc constraint. */
  public void jacop_count_var_ge(SimpleNode n) {
    gc.gen_jacop_count_var_ge(n);
  }

  /** Handles the jacop_regular_nfa FlatZinc constraint. */
  public void jacop_regular_nfa(SimpleNode n) {
    gc.gen_jacop_regular_nfa(n);
  }

  /** Handles the jacop_alldifferent_opt FlatZinc constraint. */
  public void jacop_alldifferent_opt(SimpleNode n) {
    gc.gen_jacop_alldifferent_opt(n);
  }

  /** Handles the jacop_sum_set FlatZinc constraint. */
  public void jacop_sum_set(SimpleNode n) {
    sc.gen_jacop_sum_set(n);
  }

  /** Handles the jacop_array_var_int_element_nonshifted FlatZinc constraint. */
  public void jacop_array_var_int_element_nonshifted(SimpleNode n) {
    ec.gen_jacop_array_var_int_element_nonshifted(n);
  }

  /** Handles the jacop_array_var_bool_element_nonshifted FlatZinc constraint. */
  public void jacop_array_var_bool_element_nonshifted(SimpleNode n) {
    ec.gen_jacop_array_var_int_element_nonshifted(n);
  }

  /** Handles the jacop_count_var_reif FlatZinc constraint. */
  public void jacop_count_var_reif(SimpleNode n) {
    gc.gen_jacop_count_var_reif(n);
  }

  /**
   * It posts a positive table over the given variables.
   *
   * @param v the variables.
   * @param rows the rows of the table.
   */
  public void poseTable(IntVar[] v, int[][] rows) {
    int[] flat = new int[rows.length * v.length];
    for (int r = 0; r < rows.length; r++) {
      System.arraycopy(rows[r], 0, flat, r * v.length, v.length);
    }
    gc.poseTableRows(v, flat);
  }

  /** Handles the jacop_count_values FlatZinc constraint. */
  public void jacop_count_values(SimpleNode n) {
    gc.gen_jacop_count_values(n);
  }

  /** Handles the jacop_count_values_bounds FlatZinc constraint. */
  public void jacop_count_values_bounds(SimpleNode n) {
    gc.gen_jacop_count_values_bounds(n);
  }

  /** Handles the count_eq_imp FlatZinc constraint. */
  public void count_eq_imp(SimpleNode n) {
    gc.gen_count_eq_imp(n);
  }

  /** Handles the jacop_count_bounds FlatZinc constraint. */
  public void jacop_count_bounds(SimpleNode n) {
    gc.gen_jacop_count_bounds(n);
  }

  /** Handles the jacop_atleast FlatZinc constraint. */
  public void jacop_atleast(SimpleNode n) {
    gc.gen_jacop_atleast(n);
  }

  /** Handles the jacop_atleast_reif FlatZinc constraint. */
  public void jacop_atleast_reif(SimpleNode n) {
    gc.gen_jacop_atleast_reif(n);
  }

  /** Handles the jacop_atmost FlatZinc constraint. */
  public void jacop_atmost(SimpleNode n) {
    gc.gen_jacop_atmost(n);
  }

  /** Handles the jacop_atmost_reif FlatZinc constraint. */
  public void jacop_atmost_reif(SimpleNode n) {
    gc.gen_jacop_atmost_reif(n);
  }

  /** Handles the jacop_nvalue FlatZinc constraint. */
  public void jacop_nvalue(SimpleNode n) {
    if (!booleanNValue(n)) {
      gc.gen_jacop_nvalue(n);
    }
  }

  /**
   * An nvalue over 0/1 variables with a fixed count is a pair of clauses or a chain of
   * equivalences: two values say that not all of the variables are equal (x1 \/ ... \/ xk and not
   * x1 \/ ... \/ not xk, the not-all-equal triples of the Boolean Pythagorean triples problem), one
   * value that they all are. Posted as clauses when Boolean constraints become clauses, so that
   * lazy clause generation explains them by the clauses and a model of such clauses alone goes to
   * JaSAT whole ({@code PureClauseModel}).
   *
   * @return true when the constraint was posted as clauses
   */
  private boolean booleanNValue(SimpleNode node) {
    if (!support.options.useSat()
        || "false".equalsIgnoreCase(System.getProperty("org.jacop.fz.booleanNValue"))) {
      return false;
    }
    IntVar n = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar[] x = support.unique(support.getVarArray((SimpleNode) node.jjtGetChild(1)));
    if (!n.singleton() || x.length < 2) {
      return false;
    }
    for (IntVar v : x) {
      if (v.min() < 0 || v.max() > 1) {
        return false;
      }
    }
    if (n.value() != 1 && n.value() != 2) {
      return false;
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% nvalue(" + n.value() + ") over " + x.length + " 0/1 variables as clauses");
    }
    IntVar[] none = new IntVar[0];
    if (n.value() == 2) {
      bc.poseClause(x, none);
      bc.poseClause(none, x);
      return true;
    }
    if (n.value() == 1) {
      for (int i = 1; i < x.length; i++) {
        bc.poseClause(new IntVar[] {x[i]}, new IntVar[] {x[0]});
        bc.poseClause(new IntVar[] {x[0]}, new IntVar[] {x[i]});
      }
      return true;
    }
    return false;
  }

  /** Handles the jacop_minimum_arg_int FlatZinc constraint. */
  public void jacop_minimum_arg_int(SimpleNode n) {
    gc.gen_jacop_minimum_arg_int(n);
  }

  /** Handles the jacop_minimum_arg_bool FlatZinc constraint. */
  public void jacop_minimum_arg_bool(SimpleNode n) {
    gc.gen_jacop_minimum_arg_int(n);
  }

  /** Handles the jacop_minimum FlatZinc constraint. */
  public void jacop_minimum(SimpleNode n) {
    gc.gen_jacop_minimum(n);
  }

  /** Handles the jacop_maximum_arg_int FlatZinc constraint. */
  public void jacop_maximum_arg_int(SimpleNode n) {
    gc.gen_jacop_maximum_arg_int(n);
  }

  /** Handles the jacop_maximum_arg_bool FlatZinc constraint. */
  public void jacop_maximum_arg_bool(SimpleNode n) {
    gc.gen_jacop_maximum_arg_int(n);
  }

  /** Handles the jacop_maximum FlatZinc constraint. */
  public void jacop_maximum(SimpleNode n) {
    gc.gen_jacop_maximum(n);
  }

  /** Handles the jacop_member_int FlatZinc constraint. */
  public void jacop_member_int(SimpleNode n) {
    gc.gen_jacop_member(n);
  }

  /** Handles the jacop_member_int_reif FlatZinc constraint. */
  public void jacop_member_int_reif(SimpleNode n) {
    gc.gen_jacop_member_reif(n);
  }

  /** Handles the jacop_member_bool FlatZinc constraint. */
  public void jacop_member_bool(SimpleNode n) {
    gc.gen_jacop_member(n);
  }

  /** Handles the jacop_member_bool_reif FlatZinc constraint. */
  public void jacop_member_bool_reif(SimpleNode n) {
    gc.gen_jacop_member_reif(n);
  }

  /** Handles the jacop_table_int FlatZinc constraint. */
  public void jacop_table_int(SimpleNode n) {
    gc.gen_jacop_table_int(n);
  }

  /** Handles the jacop_table_bool FlatZinc constraint. */
  public void jacop_table_bool(SimpleNode n) {
    gc.gen_jacop_table_int(n);
  }

  /** Handles the jacop_short_table_int FlatZinc constraint. */
  public void jacop_short_table_int(SimpleNode n) {
    if (!gc.shortTableAsClause(n, bc::poseClause)) {
      gc.gen_jacop_short_table_int(n);
    }
  }

  /** Handles the jacop_negative_table_int FlatZinc constraint. */
  public void jacop_negative_table_int(SimpleNode n) {
    if (!gc.negativeTableAsClauses(n, bc::poseClause)) {
      gc.gen_jacop_negative_table_int(n);
    }
  }

  /** Handles the jacop_table_int_reif FlatZinc constraint. */
  public void jacop_table_int_reif(SimpleNode n) {
    gc.gen_jacop_table_int_reif(n, false);
  }

  /** Handles the jacop_table_bool_reif FlatZinc constraint. */
  public void jacop_table_bool_reif(SimpleNode n) {
    gc.gen_jacop_table_int_reif(n, false);
  }

  /** Handles the jacop_table_int_imp FlatZinc constraint. */
  public void jacop_table_int_imp(SimpleNode n) {
    gc.gen_jacop_table_int_reif(n, true);
  }

  /** Handles the jacop_table_bool_imp FlatZinc constraint. */
  public void jacop_table_bool_imp(SimpleNode n) {
    gc.gen_jacop_table_int_reif(n, true);
  }

  /** Handles the jacop_assignment FlatZinc constraint. */
  public void jacop_assignment(SimpleNode n) {
    gc.gen_jacop_assignment(n);
  }

  /** Handles the jacop_regular FlatZinc constraint. */
  public void jacop_regular(SimpleNode n) {
    gc.gen_jacop_regular(n);
  }

  /** Handles the jacop_cost_regular FlatZinc constraint. */
  public void jacop_cost_regular(SimpleNode n) {
    gc.gen_jacop_cost_regular(n);
  }

  /** Handles the jacop_cost_mdd FlatZinc constraint. */
  public void jacop_cost_mdd(SimpleNode n) {
    gc.gen_jacop_cost_mdd(n);
  }

  /** Handles the jacop_chance_table FlatZinc constraint. */
  public void jacop_chance_table(SimpleNode n) {
    gc.gen_jacop_chance_table(n);
  }

  /** Handles the jacop_prob_mdd FlatZinc constraint. */
  public void jacop_prob_mdd(SimpleNode n) {
    gc.gen_jacop_prob_mdd(n);
  }

  /** Handles the jacop_chance_sum FlatZinc constraint. */
  public void jacop_chance_sum(SimpleNode n) {
    gc.gen_jacop_chance_sum(n);
  }

  /** Handles the jacop_scenario_chance FlatZinc constraint. */
  public void jacop_scenario_chance(SimpleNode n) {
    gc.gen_jacop_scenario_chance(n);
  }

  /** Handles the jacop_mdd FlatZinc constraint. */
  public void jacop_mdd(SimpleNode n) {
    gc.gen_jacop_mdd(n);
  }

  /** Handles the jacop_regular_set FlatZinc constraint. */
  public void jacop_regular_set(SimpleNode n) {
    gc.gen_jacop_regular_set(n);
  }

  /** Handles the jacop_knapsack FlatZinc constraint. */
  public void jacop_knapsack(SimpleNode n) {
    gc.gen_jacop_knapsack(n);
  }

  /** Handles the jacop_sequence FlatZinc constraint. */
  public void jacop_sequence(SimpleNode n) {
    gc.gen_jacop_sequence(n);
  }

  /** Handles the jacop_deviation FlatZinc constraint. */
  public void jacop_deviation(SimpleNode n) {
    gc.gen_jacop_balance(n, false);
  }

  /**
   * Handles the jacop_reservoir FlatZinc constraint: nothing to do here, since {@link
   * PrecedenceDetector} posts it once the precedences of the model are known.
   *
   * @param n the constraint node.
   */
  public void jacop_reservoir(SimpleNode n) {
    // posted by PrecedenceDetector
  }

  /** Handles the jacop_spread FlatZinc constraint. */
  public void jacop_spread(SimpleNode n) {
    gc.gen_jacop_balance(n, true);
  }

  /** Handles the jacop_stretch FlatZinc constraint. */
  public void jacop_stretch(SimpleNode n) {
    gc.gen_jacop_stretch(n);
  }

  /** Handles the jacop_disjoint FlatZinc constraint. */
  public void jacop_disjoint(SimpleNode n) {
    gc.gen_jacop_disjoint(n);
  }

  /** Handles the jacop_networkflow FlatZinc constraint. */
  public void jacop_networkflow(SimpleNode n) {
    gc.gen_jacop_networkflow(n);
  }

  /** Handles the jacop_lex_less_int FlatZinc constraint. */
  public void jacop_lex_less_int(SimpleNode n) {
    gc.gen_jacop_lex_less_int(n);
  }

  /** Handles the jacop_lex_less_bool FlatZinc constraint. */
  public void jacop_lex_less_bool(SimpleNode n) {
    gc.gen_jacop_lex_less_int(n);
  }

  /** Handles the jacop_lex_lesseq_int FlatZinc constraint. */
  public void jacop_lex_lesseq_int(SimpleNode n) {
    gc.gen_jacop_lex_lesseq_int(n);
  }

  /** Handles the jacop_lex_lesseq_bool FlatZinc constraint. */
  public void jacop_lex_lesseq_bool(SimpleNode n) {
    gc.gen_jacop_lex_lesseq_int(n);
  }

  /** Handles the jacop_all_different_lists FlatZinc constraint. */
  public void jacop_all_different_lists(SimpleNode n) {
    gc.gen_jacop_all_different_lists(n);
  }

  /** Handles the jacop_all_different_lists_except FlatZinc constraint. */
  public void jacop_all_different_lists_except(SimpleNode n) {
    gc.gen_jacop_all_different_lists(n);
  }

  /** Handles the jacop_lex_chain_less_int FlatZinc constraint. */
  public void jacop_lex_chain_less_int(SimpleNode n) {
    gc.gen_jacop_lex_chain(n, true);
  }

  /** Handles the jacop_lex_chain_less_bool FlatZinc constraint. */
  public void jacop_lex_chain_less_bool(SimpleNode n) {
    gc.gen_jacop_lex_chain(n, true);
  }

  /** Handles the jacop_lex_chain_lesseq_int FlatZinc constraint. */
  public void jacop_lex_chain_lesseq_int(SimpleNode n) {
    gc.gen_jacop_lex_chain(n, false);
  }

  /** Handles the jacop_lex_chain_lesseq_bool FlatZinc constraint. */
  public void jacop_lex_chain_lesseq_bool(SimpleNode n) {
    gc.gen_jacop_lex_chain(n, false);
  }

  /** Handles the jacop_increasing FlatZinc constraint. */
  public void jacop_increasing(SimpleNode n) {
    gc.gen_jacop_increasing(n, false);
  }

  /** Handles the jacop_decreasing FlatZinc constraint. */
  public void jacop_decreasing(SimpleNode n) {
    gc.gen_jacop_decreasing(n, false);
  }

  /** Handles the jacop_strictly_increasing FlatZinc constraint. */
  public void jacop_strictly_increasing(SimpleNode n) {
    gc.gen_jacop_increasing(n, true);
  }

  /** Handles the jacop_strictly_decreasing FlatZinc constraint. */
  public void jacop_strictly_decreasing(SimpleNode n) {
    gc.gen_jacop_decreasing(n, true);
  }

  /** Handles the jacop_value_precede_int FlatZinc constraint. */
  public void jacop_value_precede_int(SimpleNode n) {
    gc.gen_jacop_value_precede_int(n);
  }

  /** Handles the jacop_value_precede_chain_int FlatZinc constraint. */
  public void jacop_value_precede_chain_int(SimpleNode n) {
    gc.gen_jacop_value_precede_chain_int(n);
  }

  /** Handles the jacop_bin_packing FlatZinc constraint. */
  public void jacop_bin_packing(SimpleNode n) {
    gc.gen_jacop_bin_packing(n);
  }

  /** Handles the jacop_bin_packing_capacity FlatZinc constraint. */
  public void jacop_bin_packing_capacity(SimpleNode n) {
    gc.gen_jacop_bin_packing_capacity(n);
  }

  /** Handles the jacop_float_maximum FlatZinc constraint. */
  public void jacop_float_maximum(SimpleNode n) {
    gc.gen_jacop_float_maximum(n);
  }

  /** Handles the jacop_float_minimum FlatZinc constraint. */
  public void jacop_float_minimum(SimpleNode n) {
    gc.gen_jacop_float_minimum(n);
  }

  /** Handles the jacop_geost FlatZinc constraint. */
  public void jacop_geost(SimpleNode n) {
    gc.gen_jacop_geost(n);
  }

  /** Handles the jacop_geost_bb FlatZinc constraint. */
  public void jacop_geost_bb(SimpleNode n) {
    gc.gen_jacop_geost_bb(n);
  }

  // if-then-else constraints
  /** Handles the jacop_if_then_else_int FlatZinc constraint. */
  public void jacop_if_then_else_int(SimpleNode n) {
    gc.gen_jacop_if_then_else_int(n);
  }

  /** Handles the jacop_if_then_else_bool FlatZinc constraint. */
  public void jacop_if_then_else_bool(SimpleNode n) {
    gc.gen_jacop_if_then_else_bool(n);
  }

  /** Handles the jacop_if_then_else_float FlatZinc constraint. */
  public void jacop_if_then_else_float(SimpleNode n) {
    gc.gen_jacop_if_then_else_float(n);
  }

  /** Handles the jacop_if_then_else_set FlatZinc constraint. */
  public void jacop_if_then_else_set(SimpleNode n) {
    gc.gen_jacop_if_then_else_set(n);
  }

  /** Handles the jacop_channel FlatZinc constraint. */
  public void jacop_channel(SimpleNode n) {
    gc.gen_jacop_channel(n);
  }

  /**
   * It tells whether every constraint of the model is a clause or a negative table.
   *
   * @param clauseModel true when the model has only clauses and negative tables.
   */
  public void setClauseModel(boolean clauseModel) {
    gc.clauseModel = clauseModel;
  }

  /** Handles the jacop_all_equal_int FlatZinc constraint. */
  public void jacop_all_equal_int(SimpleNode n) {
    gc.gen_jacop_all_equal_int(n);
  }

  /** Handles the jacop_all_equal_int_reif FlatZinc constraint. */
  public void jacop_all_equal_int_reif(SimpleNode n) {
    gc.gen_jacop_all_equal_int_reif(n);
  }

  /** Handles the jacop_seq_precede_chain_int FlatZinc constraint. */
  public void jacop_seq_precede_chain_int(SimpleNode n) {
    gc.gen_jacop_seq_precede_chain_int(n);
  }

  /** Handles the jacop_inter_distance FlatZinc constraint. */
  public void jacop_inter_distance(SimpleNode n) {
    gc.gen_jacop_inter_distance(n);
  }

  /** Handles the jacop_multi_inter_distance FlatZinc constraint. */
  public void jacop_multi_inter_distance(SimpleNode n) {
    gc.gen_jacop_multi_inter_distance(n);
  }

  /** Handles the jacop_sort FlatZinc constraint. */
  public void jacop_sort(SimpleNode n) {
    gc.gen_jacop_sort(n);
  }

  /** Handles the jacop_sort_permutation FlatZinc constraint. */
  public void jacop_sort_permutation(SimpleNode n) {
    gc.gen_jacop_sort_permutation(n);
  }

  // =========== optional constraints ===========

  /** Handles the jacop_cumulative_optional FlatZinc constraint. */
  public void jacop_cumulative_optional(SimpleNode n) {
    gc.gen_jacop_cumulative_optional(n);
  }

  /** Handles the jacop_cumulatives FlatZinc constraint. */
  public void jacop_cumulatives(SimpleNode n) {
    gc.gen_jacop_cumulatives(n);
  }

  /** Handles the jacop_cumulatives_optional FlatZinc constraint. */
  public void jacop_cumulatives_optional(SimpleNode n) {
    gc.gen_jacop_cumulatives(n);
  }

  /** Handles the jacop_disjunctive_optional FlatZinc constraint. */
  public void jacop_disjunctive_optional(SimpleNode n) {
    gc.gen_jacop_disjunctive_optional(n);
  }

  /** Handles the jacop_disjunctive_setup FlatZinc constraint. */
  public void jacop_disjunctive_setup(SimpleNode n) {
    gc.gen_jacop_disjunctive_setup(n);
  }

  /** Handles the jacop_disjunctive_setup_optional FlatZinc constraint. */
  public void jacop_disjunctive_setup_optional(SimpleNode n) {
    gc.gen_jacop_disjunctive_setup(n);
  }

  /** Handles the jacop_disjunctive_strict_optional FlatZinc constraint. */
  public void jacop_disjunctive_strict_optional(SimpleNode n) {
    gc.gen_jacop_disjunctive_strict_optional(n);
  }

  /** Handles the jacop_alternative FlatZinc constraint. */
  public void jacop_alternative(SimpleNode n) {
    gc.gen_jacop_alternative(n);
  }

  /** Handles the jacop_span FlatZinc constraint. */
  public void jacop_span(SimpleNode n) {
    gc.gen_jacop_span(n);
  }

  // Set constrints
  /** Handles the set_card FlatZinc constraint. */
  public void set_card(SimpleNode n) {
    sc.gen_set_card(n);
  }

  /** Handles the set_diff FlatZinc constraint. */
  public void set_diff(SimpleNode n) {
    sc.gen_set_diff(n);
  }

  /** Handles the set_eq FlatZinc constraint. */
  public void set_eq(SimpleNode n) {
    sc.gen_set_eq(n);
  }

  /** Handles the set_eq_reif FlatZinc constraint. */
  public void set_eq_reif(SimpleNode n) {
    sc.gen_set_eq_reif(n);
  }

  /** Handles the set_in FlatZinc constraint. */
  public void set_in(SimpleNode n) {
    sc.gen_set_in(n);
  }

  /** Handles the set_in_reif FlatZinc constraint. */
  public void set_in_reif(SimpleNode n) {
    sc.gen_set_in_reif(n);
  }

  /** Handles the set_in_imp FlatZinc constraint. */
  public void set_in_imp(SimpleNode n) {
    sc.gen_set_in_imp(n);
  }

  /** Handles the set_intersect FlatZinc constraint. */
  public void set_intersect(SimpleNode n) {
    sc.gen_set_intersect(n);
  }

  /** Handles the set_le FlatZinc constraint. */
  public void set_le(SimpleNode n) {
    sc.gen_set_le(n);
  }

  /** Handles the set_le_reif FlatZinc constraint. */
  public void set_le_reif(SimpleNode n) {
    sc.gen_set_le_reif(n);
  }

  /** Handles the set_lt FlatZinc constraint. */
  public void set_lt(SimpleNode n) {
    sc.gen_set_lt(n);
  }

  /** Handles the set_lt_reif FlatZinc constraint. */
  public void set_lt_reif(SimpleNode n) {
    sc.gen_set_lt_reif(n);
  }

  /** Handles the set_ne FlatZinc constraint. */
  public void set_ne(SimpleNode n) {
    sc.gen_set_ne(n);
  }

  /** Handles the set_ne_reif FlatZinc constraint. */
  public void set_ne_reif(SimpleNode n) {
    sc.gen_set_ne_reif(n);
  }

  /** Handles the set_subset FlatZinc constraint. */
  public void set_subset(SimpleNode n) {
    sc.gen_set_subset(n);
  }

  /** Handles the set_subset_reif FlatZinc constraint. */
  public void set_subset_reif(SimpleNode n) {
    sc.gen_set_subset_reif(n);
  }

  /** Handles the set_superset FlatZinc constraint (x is a superset of y). */
  public void set_superset(SimpleNode n) {
    sc.gen_set_superset(n);
  }

  /** Handles the set_superset_reif FlatZinc constraint (r iff x is a superset of y). */
  public void set_superset_reif(SimpleNode n) {
    sc.gen_set_superset_reif(n);
  }

  /** Handles the set_symdiff FlatZinc constraint. */
  public void set_symdiff(SimpleNode n) {
    sc.gen_set_symdiff(n);
  }

  /** Handles the set_union FlatZinc constraint. */
  public void set_union(SimpleNode n) {
    sc.gen_set_union(n);
  }

  /** Handles the jacop_int_set_channel FlatZinc constraint. */
  public void jacop_int_set_channel(SimpleNode n) {
    sc.gen_int_set_channel(n);
  }

  /** Handles the jacop_link_set_to_booleans FlatZinc constraint. */
  public void jacop_link_set_to_booleans(SimpleNode n) {
    sc.gen_link_set_to_booleans(n);
  }

  /** Handles the jacop_all_disjoint FlatZinc constraint. */
  public void jacop_all_disjoint(SimpleNode n) {
    sc.gen_all_disjoint(n);
  }

  /** Handles the jacop_partition_set FlatZinc constraint. */
  public void jacop_partition_set(SimpleNode n) {
    sc.gen_partition_set(n);
  }

  // Floating-point comparisons
  /** Handles the float_eq FlatZinc constraint. */
  public void float_eq(SimpleNode n) {
    fcc.gen_float_eq(n);
  }

  /** Handles the float_eq_reif FlatZinc constraint. */
  public void float_eq_reif(SimpleNode n) {
    fcc.gen_float_eq_reif(n);
  }

  /** Handles the float_ne FlatZinc constraint. */
  public void float_ne(SimpleNode n) {
    fcc.gen_float_ne(n);
  }

  /** Handles the float_ne_reif FlatZinc constraint. */
  public void float_ne_reif(SimpleNode n) {
    fcc.gen_float_ne_reif(n);
  }

  /** Handles the float_le FlatZinc constraint. */
  public void float_le(SimpleNode n) {
    fcc.gen_float_le(n);
  }

  /** Handles the float_le_reif FlatZinc constraint. */
  public void float_le_reif(SimpleNode n) {
    fcc.gen_float_le_reif(n);
  }

  /** Handles the float_lt FlatZinc constraint. */
  public void float_lt(SimpleNode n) {
    fcc.gen_float_lt(n);
  }

  /** Handles the float_lt_reif FlatZinc constraint. */
  public void float_lt_reif(SimpleNode n) {
    fcc.gen_float_lt_reif(n);
  }

  // Floating-point linear constraint
  /** Handles the float_lin_eq FlatZinc constraint. */
  public void float_lin_eq(SimpleNode n) {
    flc.gen_float_lin_eq(n);
  }

  /** Handles the float_lin_eq_reif FlatZinc constraint. */
  public void float_lin_eq_reif(SimpleNode n) {
    flc.gen_float_lin_eq_reif(n);
  }

  /** Handles the float_lin_le FlatZinc constraint. */
  public void float_lin_le(SimpleNode n) {
    flc.gen_float_lin_le(n);
  }

  /** Handles the float_lin_le_reif FlatZinc constraint. */
  public void float_lin_le_reif(SimpleNode n) {
    flc.gen_float_lin_le_reif(n);
  }

  /** Handles the float_lin_lt FlatZinc constraint. */
  public void float_lin_lt(SimpleNode n) {
    flc.gen_float_lin_lt(n);
  }

  /** Handles the float_lin_lt_reif FlatZinc constraint. */
  public void float_lin_lt_reif(SimpleNode n) {
    flc.gen_float_lin_lt_reif(n);
  }

  /** Handles the float_lin_ne FlatZinc constraint. */
  public void float_lin_ne(SimpleNode n) {
    flc.gen_float_lin_ne(n);
  }

  /** Handles the float_lin_ne_reif FlatZinc constraint. */
  public void float_lin_ne_reif(SimpleNode n) {
    flc.gen_float_lin_ne_reif(n);
  }

  // Floating-point operations
  /** Handles the float_abs FlatZinc constraint. */
  public void float_abs(SimpleNode n) {
    foc.gen_float_abs(n);
  }

  /** Handles the float_acos FlatZinc constraint. */
  public void float_acos(SimpleNode n) {
    foc.gen_float_acos(n);
  }

  /** Handles the float_asin FlatZinc constraint. */
  public void float_asin(SimpleNode n) {
    foc.gen_float_asin(n);
  }

  /** Handles the float_atan FlatZinc constraint. */
  public void float_atan(SimpleNode n) {
    foc.gen_float_atan(n);
  }

  /** Handles the float_cos FlatZinc constraint. */
  public void float_cos(SimpleNode n) {
    foc.gen_float_cos(n);
  }

  /** Handles the float_exp FlatZinc constraint. */
  public void float_exp(SimpleNode n) {
    foc.gen_float_exp(n);
  }

  /** Handles the float_ln FlatZinc constraint. */
  public void float_ln(SimpleNode n) {
    foc.gen_float_ln(n);
  }

  /** Handles the float_log10 FlatZinc constraint. */
  public void float_log10(SimpleNode n) {
    foc.gen_float_log10(n);
  }

  /** Handles the float_log2 FlatZinc constraint. */
  public void float_log2(SimpleNode n) {
    foc.gen_float_log2(n);
  }

  /** Handles the jacop_piecewise_linear FlatZinc constraint. */
  public void jacop_piecewise_linear(SimpleNode n) {
    foc.gen_jacop_piecewise_linear(n);
  }

  /** Handles the float_sinh FlatZinc constraint. */
  public void float_sinh(SimpleNode n) {
    foc.gen_float_sinh(n);
  }

  /** Handles the float_cosh FlatZinc constraint. */
  public void float_cosh(SimpleNode n) {
    foc.gen_float_cosh(n);
  }

  /** Handles the float_tanh FlatZinc constraint. */
  public void float_tanh(SimpleNode n) {
    foc.gen_float_tanh(n);
  }

  /** Handles the float_asinh FlatZinc constraint. */
  public void float_asinh(SimpleNode n) {
    foc.gen_float_asinh(n);
  }

  /** Handles the float_acosh FlatZinc constraint. */
  public void float_acosh(SimpleNode n) {
    foc.gen_float_acosh(n);
  }

  /** Handles the float_atanh FlatZinc constraint. */
  public void float_atanh(SimpleNode n) {
    foc.gen_float_atanh(n);
  }

  /** Handles the float_sqrt FlatZinc constraint. */
  public void float_sqrt(SimpleNode n) {
    foc.gen_float_sqrt(n);
  }

  /** Handles the float_sin FlatZinc constraint. */
  public void float_sin(SimpleNode n) {
    foc.gen_float_sin(n);
  }

  /** Handles the float_tan FlatZinc constraint. */
  public void float_tan(SimpleNode n) {
    foc.gen_float_tan(n);
  }

  /** Handles the float_max FlatZinc constraint. */
  public void float_max(SimpleNode n) {
    foc.gen_float_max(n);
  }

  /** Handles the float_min FlatZinc constraint. */
  public void float_min(SimpleNode n) {
    foc.gen_float_min(n);
  }

  /** Handles the float_plus FlatZinc constraint. */
  public void float_plus(SimpleNode n) {
    foc.gen_float_plus(n);
  }

  /** Handles the float_times FlatZinc constraint. */
  public void float_times(SimpleNode n) {
    foc.gen_float_times(n);
  }

  /** Handles the float_div FlatZinc constraint. */
  public void float_div(SimpleNode n) {
    foc.gen_float_div(n);
  }

  /** Handles the float_pow FlatZinc constraint. */
  public void float_pow(SimpleNode n) {
    foc.gen_float_pow(n);
  }

  /** Handles the float_round FlatZinc constraint. */
  public void float_round(SimpleNode n) {
    foc.gen_float_round(n);
  }

  /** Handles the float_floor FlatZinc constraint. */
  public void float_floor(SimpleNode n) {
    foc.gen_float_floor(n);
  }

  /** Handles the float_ceil FlatZinc constraint. */
  public void float_ceil(SimpleNode n) {
    foc.gen_float_ceil(n);
  }

  // =========== graph constraints ===========

  /** Handles the jacop_graph_match FlatZinc constraint. */
  public void jacop_graph_match(SimpleNode n) {
    graph.gen_jacop_graph_match(n);
  }

  /** Handles the jacop_digraph_match FlatZinc constraint. */
  public void jacop_digraph_match(SimpleNode n) {
    graph.gen_jacop_digraph_match(n);
  }

  /** Handles the jacop_sub_graph_match FlatZinc constraint. */
  public void jacop_sub_graph_match(SimpleNode n) {
    graph.gen_jacop_sub_graph_match(n);
  }

  /** Handles the jacop_sub_digraph_match FlatZinc constraint. */
  public void jacop_sub_digraph_match(SimpleNode n) {
    graph.gen_jacop_sub_digraph_match(n);
  }

  /** Handles the jacop_clique FlatZinc constraint. */
  public void jacop_clique(SimpleNode n) {
    graph.gen_jacop_clique(n);
  }

  /** Handles the jacop_graph_isomorphism FlatZinc constraint. */
  public void jacop_graph_isomorphism(SimpleNode n) {
    graph.gen_jacop_graph_isomorphism(n);
  }

  /** Handles the jacop_reachable FlatZinc constraint. */
  public void jacop_reachable(SimpleNode n) {
    graph.gen_jacop_reachable(n, false);
  }

  /** Handles the jacop_dreachable FlatZinc constraint. */
  public void jacop_dreachable(SimpleNode n) {
    graph.gen_jacop_reachable(n, true);
  }

  /** Handles the jacop_connected FlatZinc constraint. */
  public void jacop_connected(SimpleNode n) {
    graph.gen_jacop_connected(n, false);
  }

  /** Handles the jacop_dconnected FlatZinc constraint. */
  public void jacop_dconnected(SimpleNode n) {
    graph.gen_jacop_connected(n, true);
  }

  /** Handles the jacop_dag FlatZinc constraint. */
  public void jacop_dag(SimpleNode n) {
    graph.gen_jacop_dag(n);
  }

  /** Handles the jacop_tree FlatZinc constraint. */
  public void jacop_tree(SimpleNode n) {
    graph.gen_jacop_tree(n, false);
  }

  /** Handles the jacop_dtree FlatZinc constraint. */
  public void jacop_dtree(SimpleNode n) {
    graph.gen_jacop_tree(n, true);
  }

  /** Handles the jacop_path FlatZinc constraint. */
  public void jacop_path(SimpleNode n) {
    graph.gen_jacop_path(n, false);
  }

  /** Handles the jacop_dpath FlatZinc constraint. */
  public void jacop_dpath(SimpleNode n) {
    graph.gen_jacop_path(n, true);
  }

  /** Handles the jacop_bounded_path FlatZinc constraint. */
  public void jacop_bounded_path(SimpleNode n) {
    graph.gen_jacop_bounded_path(n, false);
  }

  /** Handles the jacop_bounded_dpath FlatZinc constraint. */
  public void jacop_bounded_dpath(SimpleNode n) {
    graph.gen_jacop_bounded_path(n, true);
  }

  /** Handles the jacop_steiner FlatZinc constraint. */
  public void jacop_steiner(SimpleNode n) {
    graph.gen_jacop_steiner(n);
  }

  /** Handles the jacop_dsteiner FlatZinc constraint. */
  public void jacop_dsteiner(SimpleNode n) {
    graph.gen_jacop_dsteiner(n);
  }

  /** Handles the jacop_wst FlatZinc constraint. */
  public void jacop_wst(SimpleNode n) {
    graph.gen_jacop_wst(n);
  }

  /** Handles the jacop_dwst FlatZinc constraint. */
  public void jacop_dwst(SimpleNode n) {
    graph.gen_jacop_dwst(n);
  }

  // MiniZinc on_restart built-ins
  /** Handles the jacop_on_restart_status FlatZinc constraint. */
  public void jacop_on_restart_status(SimpleNode n) {
    rc.gen_jacop_on_restart_status(n);
  }

  /** Handles the jacop_on_restart_complete FlatZinc constraint. */
  public void jacop_on_restart_complete(SimpleNode n) {
    rc.gen_jacop_on_restart_complete(n);
  }

  /** Handles the jacop_on_restart_sol_int FlatZinc constraint. */
  public void jacop_on_restart_sol_int(SimpleNode n) {
    rc.gen_jacop_on_restart_sol_int(n);
  }

  /** Handles the jacop_on_restart_sol_float FlatZinc constraint. */
  public void jacop_on_restart_sol_float(SimpleNode n) {
    rc.gen_jacop_on_restart_sol_float(n);
  }

  /** Handles the jacop_on_restart_last_val_int FlatZinc constraint. */
  public void jacop_on_restart_last_val_int(SimpleNode n) {
    rc.gen_jacop_on_restart_last_val_int(n);
  }

  /** Handles the jacop_on_restart_last_val_float FlatZinc constraint. */
  public void jacop_on_restart_last_val_float(SimpleNode n) {
    rc.gen_jacop_on_restart_last_val_float(n);
  }

  /** Handles the jacop_on_restart_uniform_int FlatZinc constraint. */
  public void jacop_on_restart_uniform_int(SimpleNode n) {
    rc.gen_jacop_on_restart_uniform_int(n);
  }

  /** Handles the jacop_on_restart_uniform_float FlatZinc constraint. */
  public void jacop_on_restart_uniform_float(SimpleNode n) {
    rc.gen_jacop_on_restart_uniform_float(n);
  }

  /** Handles the jacop_on_restart_sol_bool FlatZinc constraint. */
  public void jacop_on_restart_sol_bool(SimpleNode n) {
    rc.gen_jacop_on_restart_sol_int(n);
  }

  /** Handles the jacop_on_restart_last_val_bool FlatZinc constraint. */
  public void jacop_on_restart_last_val_bool(SimpleNode n) {
    rc.gen_jacop_on_restart_last_val_int(n);
  }

  /**
   * Posts the clause {@code a1[0] \/ ... \/ not a2[0] \/ ...} as a bool_clause constraint.
   *
   * @param a1 the positive literals.
   * @param a2 the negative literals.
   */
  public void poseClause(IntVar[] a1, IntVar[] a2) {
    bc.poseClause(a1, a2);
  }

  /**
   * Posts the half-reified linear relation {@code b -> sum(a * x) op c}, as int_lin_eq_imp,
   * int_lin_ne_imp or int_lin_le_imp would.
   *
   * @param operation Support.EQ, Support.NE or Support.LE.
   * @param a the weights.
   * @param x the variables, distinct and not fixed.
   * @param c the right-hand side.
   * @param b the control.
   */
  public void poseLinearImplied(int operation, int[] a, IntVar[] x, int c, IntVar b) {
    lc.linearImplied(operation, a, x, c, b);
  }

  /** Handles the rucop_disjoint FlatZinc constraint. */
  public void rucop_disjoint(SimpleNode n) {
    new RucopConstraints(support).disjoint(n);
  }

  /** Handles the rucop_diff2 FlatZinc constraint. */
  public void rucop_diff2(SimpleNode n) {
    new RucopConstraints(support).diff2(n);
  }

  /** Handles the rucop_diff2_exclusive FlatZinc constraint. */
  public void rucop_diff2_exclusive(SimpleNode n) {
    new RucopConstraints(support).diff2Exclusive(n);
  }

  /** Handles the rucop_disjoint_conditional FlatZinc constraint. */
  public void rucop_disjoint_conditional(SimpleNode n) {
    new RucopConstraints(support).disjointConditional(n);
  }

  /** Handles the rucop_nogood FlatZinc constraint. */
  public void rucop_nogood(SimpleNode n) {
    new RucopConstraints(support).nogood(n);
  }

  /** Handles the rucop_simple_table FlatZinc constraint. */
  public void rucop_simple_table(SimpleNode n) {
    new RucopConstraints(support).simpleTable(n);
  }

  /** Handles the rucop_extensional_support_str FlatZinc constraint. */
  public void rucop_extensional_support_str(SimpleNode n) {
    new RucopConstraints(support).extensionalSupportStr(n);
  }

  /** Handles the rucop_extensional_conflict_va FlatZinc constraint. */
  public void rucop_extensional_conflict_va(SimpleNode n) {
    new RucopConstraints(support).extensionalConflictVa(n);
  }

  /** Handles the rucop_diffn_decomposed FlatZinc constraint. */
  public void rucop_diffn_decomposed(SimpleNode n) {
    new RucopConstraints(support).diffnDecomposed(n);
  }

  /**
   * Handles the rucop_geost_bb_holes FlatZinc constraint: jacop_geost_bb with holes in its area.
   */
  public void rucop_geost_bb_holes(SimpleNode n) {
    gc.gen_jacop_geost_bb(n);
  }

  /** Handles the rucop_affine_view FlatZinc constraint. */
  public void rucop_affine_view(SimpleNode n) {
    new RucopConstraints(support).affineView(n);
  }

  /** Handles the rucop_ain_s FlatZinc constraint. */
  public void rucop_ain_s(SimpleNode n) {
    new RucopConstraints(support).ainS(n);
  }

  /** Handles the rucop_sin_a FlatZinc constraint. */
  public void rucop_sin_a(SimpleNode n) {
    new RucopConstraints(support).sinA(n);
  }

  /** Handles the rucop_xeq_a FlatZinc constraint. */
  public void rucop_xeq_a(SimpleNode n) {
    new RucopConstraints(support).xeqA(n);
  }

  /** Handles the rucop_card_a FlatZinc constraint. */
  public void rucop_card_a(SimpleNode n) {
    new RucopConstraints(support).cardA(n);
  }

  /** Handles the rucop_match FlatZinc constraint. */
  public void rucop_match(SimpleNode n) {
    new RucopConstraints(support).match(n);
  }

  /** Handles the rucop_mdd_table FlatZinc constraint. */
  public void rucop_mdd_table(SimpleNode n) {
    new RucopConstraints(support).mddTable(n);
  }

  /** Handles the rucop_mdd_reuse FlatZinc constraint. */
  public void rucop_mdd_reuse(SimpleNode n) {
    new RucopConstraints(support).mddReuse(n);
  }

  /** Handles the rucop_mdd_regular FlatZinc constraint. */
  public void rucop_mdd_regular(SimpleNode n) {
    new RucopConstraints(support).mddRegular(n);
  }
}
