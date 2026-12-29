/*
 * SearchPrecisionBound.java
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz;

import org.jacop.floats.core.FloatDomain;

/**
 * Declares, before any constraint is posted, the coarsest float precision the model will be
 * searched at ({@link FloatDomain#declarePrecisionBound}): the current one (--precision) and that
 * of every float_search annotation of the solve item, which a search sets only once it starts. A
 * precision that is no number literal or parameter leaves the bound undeclared. Only when the front
 * end runs the search itself, and until it ends: a model only loaded (FlatzincLoader) is searched
 * by its caller at any precision.
 */
final class SearchPrecisionBound {

  private SearchPrecisionBound() {}

  /**
   * Declares the coarsest precision of the model.
   *
   * @param model the model
   * @param dict the parameters of the model
   */
  static void declare(SimpleNode model, Tables dict) {
    ASTSolveItem item = solveItem(model);
    double bound =
        item == null ? FloatDomain.precision() : coarsest(item, dict, FloatDomain.precision());
    FloatDomain.declarePrecisionBound(bound);
  }

  /** Takes the declared precision back, once the model is solved (or only loaded). */
  static void clear() {
    FloatDomain.declarePrecisionBound(Double.NaN);
  }

  // the solve item, a child of the model or of its end
  private static ASTSolveItem solveItem(Node node) {
    for (int i = node.jjtGetNumChildren() - 1; i >= 0; i--) {
      Node child = node.jjtGetChild(i);
      if (child instanceof ASTSolveItem item) {
        return item;
      }
      if (child instanceof ASTModelEnd) {
        ASTSolveItem item = solveItem(child);
        if (item != null) {
          return item;
        }
      }
    }
    return null;
  }

  // the coarsest of p and the precisions of the float_search annotations under node, NaN when one
  // is not known
  private static double coarsest(Node node, Tables dict, double p) {
    if (node instanceof ASTAnnotation a
        && "float_search".equals(a.getAnnId())
        && a.jjtGetNumChildren() > 1) {
      p = Math.max(p, precision(a.jjtGetChild(1), dict));
    }
    for (int i = 0; i < node.jjtGetNumChildren() && !Double.isNaN(p); i++) {
      p = coarsest(node.jjtGetChild(i), dict, p);
    }
    return p;
  }

  // the precision argument of a float_search, NaN when it is no number
  private static double precision(Node arg, Tables dict) {
    // the number under its annotation expression nodes, each of one child
    Node e = arg;
    while (!(e instanceof ASTScalarFlatExpr) && e.jjtGetNumChildren() == 1) {
      e = e.jjtGetChild(0);
    }
    if (e instanceof ASTScalarFlatExpr s) {
      switch (s.getType()) {
        case 0 -> {
          return s.getInt();
        }
        case 5 -> {
          return s.getFloat();
        }
        case 2 -> {
          Double f = dict.checkFloat(s.getIdent());
          Integer i = dict.checkInt(s.getIdent());
          return f != null ? f : i != null ? i : Double.NaN;
        }
        default -> {
          return Double.NaN;
        }
      }
    }
    return Double.NaN;
  }
}
