/*
 * ClausalModel.java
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

import java.io.IOException;
import java.io.Writer;
import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.jasat.cdcl.CdclSolver;

/**
 * The CNF of a model compiled by {@link ClausalCompiler}: the clauses, and for each variable of the
 * model the literal of each of its values, which decode a model of the clauses into an assignment
 * of the variables.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class ClausalModel {

  private int numVars;
  // the clauses, each followed by a 0
  private final int[] clauses;
  // the clauses added after the compilation (symmetry breaking), each followed by a 0
  private int[] added = new int[64];
  private int addedSize;
  private long addedClauses;
  // the index of each variable in vars, built at the first added constraint
  private Map<IntVar, Integer> index;
  private final List<IntVar> vars;
  private final List<int[]> values;
  private final List<int[]> literals;

  ClausalModel(
      int numVars, int[] clauses, List<IntVar> vars, List<int[]> values, List<int[]> literals) {
    this.numVars = numVars;
    this.clauses = clauses;
    this.vars = vars;
    this.values = values;
    this.literals = literals;
  }

  /**
   * Returns the variables of the model that the CNF encodes.
   *
   * @return the variables, unmodifiable
   */
  public List<IntVar> variables() {
    return Collections.unmodifiableList(vars);
  }

  /**
   * Returns the number of variables of the CNF.
   *
   * @return the number of variables
   */
  public int numVars() {
    return numVars;
  }

  /**
   * Returns a solver with the clauses added, and with the values each variable lost since the
   * compilation excluded: root propagation, and the reductions that keep some solution (symmetry,
   * dominance, components), prune the store's domains, and a solution of the clauses must be one of
   * the store. The values of a variable whose constraints a reformulation dropped are not excluded:
   * the store keeps a solution of the reformulated model, in which such a variable is free, and a
   * value it gives such a variable (a component fixed to its first solution) need not extend to a
   * solution of the clauses.
   *
   * @param dropped the variables the reformulations of the front end left without constraints
   * @return the solver
   */
  public CdclSolver solver(Set<? extends Var> dropped) {
    CdclSolver solver = new CdclSolver();
    solver.ensureVars(numVars);
    for (int i = 0; i < vars.size(); i++) {
      IntVar x = vars.get(i);
      if (dropped.contains(x)) {
        continue;
      }
      int[] v = values.get(i);
      int[] lits = literals.get(i);
      for (int j = 0; j < v.length; j++) {
        if (!x.domain.contains(v[j]) && lits[j] != -1) {
          if (lits[j] == 1) {
            solver.addClause(new int[0], 0);
          } else {
            solver.addClause(new int[] {-lits[j]}, 1);
          }
        }
      }
    }
    addAll(solver, clauses, clauses.length);
    addAll(solver, added, addedSize);
    return solver;
  }

  private static void addAll(CdclSolver solver, int[] cs, int size) {
    int start = 0;
    for (int i = 0; i < size; i++) {
      if (cs[i] == 0) {
        int[] c = Arrays.copyOfRange(cs, start, i);
        solver.addClause(c, c.length);
        start = i + 1;
      }
    }
  }

  /**
   * Writes the clauses in DIMACS format.
   *
   * @param w the writer
   * @throws IOException when writing fails
   */
  public void writeDimacs(Writer w) throws IOException {
    int count = 0;
    for (int x : clauses) {
      if (x == 0) {
        count++;
      }
    }
    w.write("p cnf " + numVars + " " + (count + addedClauses) + "\n");
    StringBuilder line = new StringBuilder();
    int[] all = Arrays.copyOf(clauses, clauses.length + addedSize);
    System.arraycopy(added, 0, all, clauses.length, addedSize);
    for (int x : all) {
      line.append(x);
      if (x == 0) {
        line.append('\n');
        w.write(line.toString());
        line.setLength(0);
      } else {
        line.append(' ');
      }
    }
  }

  // ---------------------------------------------------------------- symmetry breaking constraints

  /** The largest number of clauses the symmetry breaking constraints may add. */
  private static final long MAX_ADDED = 2_000_000L;

  // the literals of the values of x, in the order of values(x); null when the CNF does not have x
  private int[] lits(IntVar x) {
    if (index == null) {
      index = new IdentityHashMap<>();
      for (int i = 0; i < vars.size(); i++) {
        index.put(vars.get(i), i);
      }
    }
    Integer i = index.get(x);
    if (i != null) {
      return literals.get(i);
    }
    return x.singleton() ? new int[] {TRUE} : null;
  }

  private int[] vals(IntVar x) {
    Integer i = index.get(x);
    return i != null ? values.get(i) : new int[] {x.value()};
  }

  // the literal of x = v, given the values and literals of x
  private static int eq(int[] vals, int[] lits, int v) {
    int i = Arrays.binarySearch(vals, v);
    return i >= 0 ? lits[i] : FALSE;
  }

  private void clause(int... c) {
    for (int l : c) {
      if (l == TRUE) {
        return;
      }
    }
    for (int l : c) {
      if (l != FALSE) {
        push(l);
      }
    }
    push(0);
    addedClauses++;
  }

  private void push(int l) {
    if (addedSize == added.length) {
      added = Arrays.copyOf(added, 2 * added.length);
    }
    added[addedSize++] = l;
  }

  // the clauses of x <= y over the direct literals: no pair of values a > b
  private void le(int[] xv, int[] xl, int[] yv, int[] yl, int guard) {
    for (int i = 0; i < xv.length; i++) {
      for (int j = 0; j < yv.length && yv[j] < xv[i]; j++) {
        clause(-guard, -xl[i], -yl[j]);
      }
    }
  }

  /**
   * Adds the clauses of lo &le; hi.
   *
   * @param lo the smaller variable
   * @param hi the larger variable
   * @return false when the CNF does not have a variable, or the clauses would be too many; the
   *     model is then left as it was or with some clauses of the constraint only, which keep its
   *     solutions
   */
  public boolean le(IntVar lo, IntVar hi) {
    int[] l = lits(lo);
    int[] h = lits(hi);
    if (l == null || h == null || addedClauses > MAX_ADDED) {
      return false;
    }
    le(vals(lo), l, vals(hi), h, TRUE);
    return true;
  }

  /**
   * Adds the clauses of x &le;lex y for vectors of the same length: a literal e[k] for the first k
   * positions being equal, e[0] true; e[k] implies x[k] &le; y[k], and e[k] with x[k] = y[k] = v
   * implies e[k + 1] (the decomposition of Frisch, Hnich, Kiziltan, Miguel and Walsh, "Propagation
   * algorithms for lexicographic ordering constraints", Artificial Intelligence 170, 2006).
   *
   * @param x the smaller vector
   * @param y the larger vector
   * @return false when the CNF does not have a variable, the lengths differ or the clauses would be
   *     too many
   */
  public boolean lexLe(IntVar[] x, IntVar[] y) {
    if (x.length != y.length || addedClauses > MAX_ADDED) {
      return false;
    }
    for (int k = 0; k < x.length; k++) {
      if (lits(x[k]) == null || lits(y[k]) == null) {
        return false;
      }
    }
    int e = TRUE;
    for (int k = 0; k < x.length; k++) {
      int[] xv = vals(x[k]);
      int[] xl = lits(x[k]);
      int[] yv = vals(y[k]);
      int[] yl = lits(y[k]);
      le(xv, xl, yv, yl, e);
      if (k + 1 == x.length) {
        break;
      }
      int next = ++numVars;
      for (int i = 0; i < xv.length; i++) {
        int j = Arrays.binarySearch(yv, xv[i]);
        if (j >= 0) {
          clause(-e, -xl[i], -yl[j], next);
        }
      }
      e = next;
    }
    return true;
  }

  /**
   * Adds the clauses of a chain of vectors x[0] &le;lex x[1] &le;lex ... (non-strict).
   *
   * @param x the vectors
   * @return false when some pair is not encoded
   */
  public boolean lexChain(IntVar[][] x) {
    for (int c = 0; c + 1 < x.length; c++) {
      if (!lexLe(x[c], x[c + 1])) {
        return false;
      }
    }
    return true;
  }

  /**
   * Adds the clauses of value_precede_chain(chain, xs): chain[r] occurs in xs only after an earlier
   * occurrence of chain[r - 1]. A literal s[j] stands for chain[r - 1] occurring in xs[0..j]; it
   * implies s[j - 1] or xs[j] = chain[r - 1], and xs[j] = chain[r] implies s[j - 1].
   *
   * @param xs the variables
   * @param chain the values, all different
   * @return false when the CNF does not have a variable or the clauses would be too many
   */
  public boolean precede(IntVar[] xs, int[] chain) {
    if (addedClauses > MAX_ADDED) {
      return false;
    }
    for (IntVar x : xs) {
      if (lits(x) == null) {
        return false;
      }
    }
    for (int r = 1; r < chain.length; r++) {
      int prev = FALSE;
      for (int j = 0; j < xs.length; j++) {
        int[] v = vals(xs[j]);
        int[] l = lits(xs[j]);
        clause(-eq(v, l, chain[r]), prev);
        if (j + 1 == xs.length) {
          break;
        }
        int s = ++numVars;
        clause(-s, prev, eq(v, l, chain[r - 1]));
        prev = s;
      }
    }
    return true;
  }

  /**
   * Fixes the variables of the model to the values the solver's model gives them, at a new level of
   * the store.
   *
   * <p>The variables a reformulation dropped keep the values of the store, which {@link
   * #solver(Set)} does not impose on the clauses.
   *
   * @param store the store
   * @param solver the solver, after it found a model
   * @param dropped the variables the reformulations of the front end left without constraints
   * @return false when a variable has no value or a value outside its domain
   */
  public boolean fix(Store store, CdclSolver solver, Set<? extends Var> dropped) {
    store.setLevel(store.level + 1);
    for (int i = 0; i < vars.size(); i++) {
      IntVar x = vars.get(i);
      if (dropped.contains(x)) {
        continue;
      }
      int[] lits = literals.get(i);
      int value = 0;
      int found = 0;
      for (int j = 0; j < lits.length; j++) {
        if (holds(solver, lits[j])) {
          value = values.get(i)[j];
          found++;
        }
      }
      if (found != 1 || !x.domain.contains(value)) {
        return false;
      }
      if (!x.singleton()) {
        x.domain.in(store.level, x, value, value);
      }
    }
    return true;
  }

  private static final int TRUE = 1;
  private static final int FALSE = -1;

  private static boolean holds(CdclSolver solver, int lit) {
    if (lit == 1) {
      return true;
    }
    if (lit == -1) {
      return false;
    }
    boolean v = solver.modelValue(Math.abs(lit));
    return lit > 0 == v;
  }
}
