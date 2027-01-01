/*
 * FloatImageBounds.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2008 Krzysztof Kuchcinski and Radoslaw Szymanek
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.core.IntVar;
import org.jacop.floats.core.FloatVar;

/**
 * Finds the float variables declared without bounds that a function of the model defines from
 * arguments of bounded values, so that the end of JaCoP's float range, 1e150, cuts none of their
 * values: f = int2float(x) lies within the integer range, sin(x) within [-1, 1], x * y within the
 * products of the bounds of x and y. The bounds come from the declarations alone (declared domains,
 * constants, integer variables, which lie within JaCoP's integer range) through the functional
 * constraints of the model, before any constraint is posted; they decide only whether a failure may
 * come from the range, never prune.
 */
final class FloatImageBounds {

  // a bound found larger than this in magnitude does not count: far enough below the end of the
  // range, 1e150, for the rounding of the bounds below not to matter
  private static final double LIMIT = 1e140;

  // the functions whose values have a bounded magnitude over every double argument (at most
  // about 745 for the logarithms and the inverse hyperbolic functions)
  private static final Set<String> BOUNDED =
      Set.of(
          "float_sin",
          "float_cos",
          "float_atan",
          "float_tanh",
          "float_asin",
          "float_acos",
          "float_ln",
          "float_log2",
          "float_log10",
          "float_atanh",
          "float_asinh",
          "float_acosh");

  private final Tables t;
  private final Set<FloatVar> capped;
  // the bounds {low, high, integral (1) or not (0)} found for capped variables
  private final Map<FloatVar, double[]> found = new IdentityHashMap<>();
  // the floats an int2float sets: integers
  private final Set<FloatVar> integral = Collections.newSetFromMap(new IdentityHashMap<>());

  private FloatImageBounds(Tables t, Set<FloatVar> capped) {
    this.t = t;
    this.capped = capped;
  }

  /**
   * Returns the capped variables that the functional constraints bound within the range.
   *
   * @param t the tables of the model
   * @param capped the float variables declared without bounds
   * @param constraints the constraints of the model, as read
   * @return the variables found bounded
   */
  static Set<FloatVar> bounded(Tables t, Set<FloatVar> capped, List<ASTConstElem> constraints) {
    FloatImageBounds b = new FloatImageBounds(t, capped);
    for (ASTConstElem c : constraints) {
      if (c.getName().equals("int2float")
          && c.jjtGetNumChildren() == 2
          && c.jjtGetChild(1) instanceof ASTScalarFlatExpr e) {
        FloatVar f = b.floatVar(e);
        if (f != null) {
          b.integral.add(f);
        }
      }
    }
    // a definition may come before the definitions of its arguments
    for (int round = 0; round < 8; round++) {
      int before = b.found.size();
      for (ASTConstElem c : constraints) {
        b.define(c);
      }
      if (b.found.size() == before) {
        break;
      }
    }
    return b.found.keySet();
  }

  private void define(ASTConstElem c) {
    String name = c.getName();
    int n = c.jjtGetNumChildren();
    if (n < 2 || !(c.jjtGetChild(n - 1) instanceof ASTScalarFlatExpr result)) {
      return;
    }
    FloatVar r = floatVar(result);
    if (r == null || !capped.contains(r) || found.containsKey(r)) {
      return;
    }
    double[] b;
    if (name.equals("int2float") && n == 2) {
      b = bound(c.jjtGetChild(0));
    } else if (BOUNDED.contains(name) && n == 2) {
      b = new double[] {-1000, 1000, 0};
    } else if (n == 2) {
      b = unary(name, bound(c.jjtGetChild(0)));
    } else if (n == 3) {
      b = binary(name, bound(c.jjtGetChild(0)), bound(c.jjtGetChild(1)));
    } else {
      b = null;
    }
    if (b != null
        && !Double.isNaN(b[0])
        && !Double.isNaN(b[1])
        && Math.abs(b[0]) <= LIMIT
        && Math.abs(b[1]) <= LIMIT) {
      found.put(r, b);
    }
  }

  private static double[] unary(String name, double[] a) {
    if (a == null) {
      return null;
    }
    double m = Math.max(Math.abs(a[0]), Math.abs(a[1]));
    return switch (name) {
      case "float_abs" -> new double[] {0, m, a[2]};
      case "float_sqrt" -> new double[] {0, Math.sqrt(Math.max(0, a[1])) + 1, 0};
      case "float_exp" -> a[1] <= 300 ? new double[] {0, Math.exp(a[1]) * 2, 0} : null;
      case "float_sinh", "float_cosh" ->
          m <= 300 ? new double[] {-Math.cosh(m) * 2, Math.cosh(m) * 2, 0} : null;
      default -> null;
    };
  }

  private static double[] binary(String name, double[] a, double[] b) {
    if (a == null || b == null) {
      return null;
    }
    double ma = Math.max(Math.abs(a[0]), Math.abs(a[1]));
    double mb = Math.max(Math.abs(b[0]), Math.abs(b[1]));
    boolean integral = a[2] == 1 && b[2] == 1;
    return switch (name) {
      case "float_plus" -> symmetric(ma + mb, integral);
      case "float_times" -> symmetric(ma * mb, integral);
      case "float_min", "float_max" -> symmetric(Math.max(ma, mb), integral);
      case "float_div" -> {
        if (b[0] > 0 || b[1] < 0) {
          // the divisor is away from 0
          double least = b[0] > 0 ? b[0] : -b[1];
          yield symmetric(ma / least, false);
        }
        // an integral divisor other than 0 has a magnitude of at least 1
        yield b[2] == 1 ? symmetric(ma, false) : null;
      }
      case "float_pow" -> pow(a, b, ma, mb);
      default -> null;
    };
  }

  // x^y: |x|^y is at most max(1, |x|)^|y| when |x| >= 1 or y >= 0 (an integral x other than 0 has
  // |x| >= 1), and at most (least |x|)^y for a negative y and an x away from 0
  private static double[] pow(double[] x, double[] y, double mx, double my) {
    double big = Math.pow(Math.max(1, mx), my);
    if (y[0] >= 0 || x[2] == 1) {
      return symmetric(big, false);
    }
    double least = x[0] > 0 ? x[0] : x[1] < 0 ? -x[1] : 0;
    if (least <= 0) {
      return null;
    }
    return symmetric(Math.max(big, Math.pow(Math.min(1, least), -my)), false);
  }

  private static double[] symmetric(double m, boolean integral) {
    double w = m * 2 + 1;
    return new double[] {-w, w, integral ? 1 : 0};
  }

  // the bounds of an argument, or null when it may take values beyond the range
  private double[] bound(Node node) {
    if (!(node instanceof ASTScalarFlatExpr e)) {
      return null;
    }
    switch (e.getType()) {
      case 0, 1 -> {
        return new double[] {e.getInt(), e.getInt(), 1};
      }
      case 5 -> {
        double v = e.getFloat();
        return new double[] {v, v, v == Math.rint(v) ? 1 : 0};
      }
      default -> {
        // a variable or a parameter below
      }
    }
    if (e.getType() == 2 && t.intTable.containsKey(e.getIdent())) {
      int v = t.intTable.get(e.getIdent());
      return new double[] {v, v, 1};
    }
    if (e.getType() == 2 && t.floatTable.containsKey(e.getIdent())) {
      double v = t.floatTable.get(e.getIdent());
      return new double[] {v, v, v == Math.rint(v) ? 1 : 0};
    }
    FloatVar v = floatVar(e);
    if (v != null) {
      if (capped.contains(v)) {
        return found.get(v);
      }
      // declared with bounds, or a constant: its domain as declared
      return new double[] {v.min(), v.max(), integral.contains(v) ? 1 : 0};
    }
    IntVar x = intVar(e);
    return x == null ? null : new double[] {x.min(), x.max(), 1};
  }

  private FloatVar floatVar(ASTScalarFlatExpr e) {
    if (e.getType() == 2) {
      return t.variableFloatTable.get(e.getIdent());
    }
    if (e.getType() == 3) {
      FloatVar[] a = t.variableFloatArrayTable.get(e.getIdent());
      if (a != null && e.getInt() >= 0 && e.getInt() < a.length) {
        return a[e.getInt()];
      }
    }
    return null;
  }

  private IntVar intVar(Node node) {
    if (!(node instanceof ASTScalarFlatExpr e)) {
      return null;
    }
    if (e.getType() == 2) {
      return t.variableTable.get(e.getIdent());
    }
    if (e.getType() == 3) {
      IntVar[] a = t.variableArrayTable.get(e.getIdent());
      if (a != null && e.getInt() >= 0 && e.getInt() < a.length) {
        return a[e.getInt()];
      }
    }
    return null;
  }
}
