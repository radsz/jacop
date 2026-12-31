/*
 * ZeroCoefficientTerms.java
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

import java.util.Arrays;
import java.util.Set;
import org.jacop.core.IntVar;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.Node;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;

/**
 * It removes the terms of coefficient 0 from the equations {@code int_lin_eq} of a model, before
 * the detectors of the front end read them. MiniZinc drops such terms when it flattens, and
 * ZeroSumDetector, which reads these equations, took a term that does not take part in the sum for
 * one that does: it gave it the implication {@code b -> x = max(x)}. A row whose coefficients are
 * all 0 is left as it is. Only the equations are rewritten: no detector of the other rows was found
 * wrong on zero terms, and a row left with one term takes another path through the constraints.
 *
 * <p>A detector that reads a zero term as a part of a sum with nothing to add (CircuitCostDetector,
 * whose cost sums name the cost of every successor) reads the row as written through {@link
 * Support#asWritten}.
 *
 * <p>Off under {@code --proof}, which encodes the rows as given; the system property {@code
 * org.jacop.fz.zeroCoefficients} set to false turns it off.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class ZeroCoefficientTerms implements ParserTreeConstants {

  private static final Set<String> ROWS = Set.of("int_lin_eq");

  private final Support support;

  private int rows;

  /**
   * Creates the pass.
   *
   * @param support the support of the model's constraints
   */
  public ZeroCoefficientTerms(Support support) {
    this.support = support;
  }

  /**
   * Whether the pass runs.
   *
   * @return false when {@code org.jacop.fz.zeroCoefficients} is false
   */
  public static boolean enabled() {
    return !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.zeroCoefficients"));
  }

  /**
   * Removes the terms of coefficient 0 from the linear rows of the model, in place.
   *
   * @param astTree the root of the parsed model
   * @return the number of rows rewritten
   */
  public int remove(SimpleNode astTree) {
    support.forEachConstraint(astTree, this::remove);
    return rows;
  }

  private void remove(ASTConstElem c) {
    if (!ROWS.contains(c.getName()) || c.jjtGetNumChildren() < 3) {
      return;
    }
    int[] a;
    IntVar[] x;
    try {
      a = support.getIntArray((SimpleNode) c.jjtGetChild(0));
      x = support.getVarArray((SimpleNode) c.jjtGetChild(1));
    } catch (IllegalArgumentException e) {
      // a row of wrong arguments is left to the constraint that reports it
      return;
    }
    if (a == null || x == null || a.length != x.length) {
      return;
    }
    int nonZero = 0;
    for (int w : a) {
      nonZero += w != 0 ? 1 : 0;
    }
    if (nonZero == a.length || nonZero == 0) {
      return;
    }
    int[] coefficients = new int[nonZero];
    IntVar[] vars = new IntVar[nonZero];
    IntVar[] dropped = new IntVar[a.length - nonZero];
    int k = 0;
    int d = 0;
    for (int i = 0; i < a.length; i++) {
      if (a[i] != 0) {
        coefficients[k] = a[i];
        vars[k++] = x[i];
      } else {
        dropped[d++] = x[i];
      }
    }
    // only the dropped variables: the rest of the row is read from the node when it is asked for,
    // after the rewrites in place that come later (ObjectiveScaling, AffineFolding)
    support.droppedZeroTerms.put(c, dropped);
    write(c, a, coefficients, vars);
    rows++;
  }

  /**
   * The row as the detectors would read it with its zero terms: a copy of the constraint whose
   * terms are those the node has now, followed by the dropped variables with coefficient 0.
   *
   * @param support the support of the model's constraints
   * @param live the constraint node, as later rewrites left it
   * @param dropped the variables whose terms of coefficient 0 were removed
   * @return the copy, or the node itself when its terms cannot be read
   */
  static SimpleNode withZeroTerms(Support support, SimpleNode live, IntVar[] dropped) {
    int[] a;
    IntVar[] x;
    try {
      a = support.getIntArray((SimpleNode) live.jjtGetChild(0));
      x = support.getVarArray((SimpleNode) live.jjtGetChild(1));
    } catch (IllegalArgumentException e) {
      // read as the constraint does
      return live;
    }
    if (a == null || x == null || a.length != x.length) {
      return live;
    }
    int[] w = Arrays.copyOf(a, a.length + dropped.length);
    IntVar[] v = Arrays.copyOf(x, x.length + dropped.length);
    System.arraycopy(dropped, 0, v, x.length, dropped.length);
    SimpleNode view = live.copy();
    view.jjtAddChild(coefficientLiteral(w, view), 0);
    view.jjtAddChild(variableArray(support, v, view, "X_JACOP_ZERO_TERMS_"), 1);
    return view;
  }

  // the row without its zero terms in place of the first two arguments of the constraint
  private void write(ASTConstElem c, int[] a, int[] coefficients, IntVar[] vars) {
    c.jjtAddChild(coefficientLiteral(coefficients, c), 0);
    SimpleNode given = (SimpleNode) c.jjtGetChild(1);
    if (given.getId() == JJTARRAYLITERAL && given.jjtGetNumChildren() == a.length) {
      // the kept elements as written, so that a constant among them is still read as a constant
      // of the model (beyond JaCoP's range, it is noted)
      SimpleNode kept = new SimpleNode(JJTARRAYLITERAL);
      int k = 0;
      for (int i = 0; i < a.length; i++) {
        if (a[i] != 0) {
          Node element = given.jjtGetChild(i);
          element.jjtSetParent(kept);
          kept.jjtAddChild(element, k++);
        }
      }
      kept.jjtSetParent(c);
      c.jjtAddChild(kept, 1);
      return;
    }
    // a new identifier: one of the model may be read by other constraints or the output
    c.jjtAddChild(variableArray(support, vars, c, "X_JACOP_NONZERO_"), 1);
  }

  private static SimpleNode coefficientLiteral(int[] coefficients, SimpleNode parent) {
    SimpleNode literal = new SimpleNode(JJTARRAYLITERAL);
    for (int i = 0; i < coefficients.length; i++) {
      ASTScalarFlatExpr e = new ASTScalarFlatExpr(JJTSCALARFLATEXPR);
      e.setType(0);
      e.setInt(coefficients[i]);
      e.jjtSetParent(literal);
      literal.jjtAddChild(e, i);
    }
    literal.jjtSetParent(parent);
    return literal;
  }

  // a reference to a new variable array of the dictionary
  private static ASTScalarFlatExpr variableArray(
      Support support, IntVar[] vars, SimpleNode parent, String prefix) {
    String ident = prefix + support.zeroTermArrays++;
    while (support.dictionary.isIdentifier(ident)) {
      ident += "_";
    }
    support.dictionary.addVariableArray(ident, vars);
    ASTScalarFlatExpr array = new ASTScalarFlatExpr(JJTSCALARFLATEXPR);
    array.setType(2);
    array.setIdent(ident);
    array.jjtSetParent(parent);
    return array;
  }
}
