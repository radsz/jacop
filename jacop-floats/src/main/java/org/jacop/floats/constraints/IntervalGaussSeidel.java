/*
 * IntervalGaussSeidel.java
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

package org.jacop.floats.constraints;

import java.util.Arrays;
import lombok.extern.slf4j.Slf4j;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatInterval;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.util.Matrix;

/**
 * IntervalGaussSeidel implements Gauss-Seidel method for solving a system of linear equations Ax =
 * b with interval matrix A of coefficients.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class IntervalGaussSeidel {

  static final boolean DEBUG = false;

  final int maxIterations = 100;

  FloatInterval[][] A;
  FloatInterval[] b;

  /**
   * Constructs an IntervalGaussSeidel solver for the system Ax = b.
   *
   * @param a the interval matrix of coefficients
   * @param b the right-hand side vector
   */
  public IntervalGaussSeidel(FloatInterval[][] a, double[] b) {
    this(a, Arrays.stream(b).mapToObj(v -> new FloatInterval(v, v)).toArray(FloatInterval[]::new));
  }

  /**
   * It creates an interval Gauss-Seidel solver for a right-hand side known as intervals.
   *
   * @param a the interval matrix of coefficients
   * @param b the intervals of the right-hand side
   */
  public IntervalGaussSeidel(FloatInterval[][] a, FloatInterval[] b) {

    this.A = new FloatInterval[a.length][];
    for (int i = 0; i < a.length; i++) {
      this.A[i] = new FloatInterval[a[i].length];
      System.arraycopy(a[i], 0, this.A[i], 0, a[i].length);
    }
    this.b = Arrays.copyOf(b, b.length);
  }

  double minAbs(FloatInterval v) {

    if (v.min() <= 0 && v.max() >= 0) {
      return 0;
    }

    double vMin = Math.abs(v.min());
    double vMax = Math.abs(v.max());

    return Math.min(vMax, vMin);
  }

  double maxAbs(FloatInterval v) {

    double vMin = Math.abs(v.min());
    double vMax = Math.abs(v.max());

    return Math.max(vMax, vMin);
  }

  /** Applies the computed row permutation to A and b. */
  private void applyRestructuring(int[] row) {
    FloatInterval[][] tempA = new FloatInterval[A.length][A.length];
    FloatInterval[] tempb = new FloatInterval[A.length];
    for (int i = 0; i < A.length; i++) {
      tempb[i] = b[row[i]];
      System.arraycopy(A[row[i]], 0, tempA[i], 0, A[i].length);
    }
    A = tempA;
    b = tempb;
  }

  /** Returns true if row index i is suitable for currentRow (diagonal dominance). */
  private boolean isDiagonallyDominant(int i, int currentRow) {
    double sumMax = 0;
    for (int j = 0; j < A.length; j++) {
      if (j != currentRow) {
        sumMax += maxAbs(A[i][j]);
      }
    }
    return minAbs(A[i][currentRow]) > sumMax;
  }

  /**
   * Restructures the matrix to achieve diagonal dominance if possible.
   *
   * @param currentRow the current row being processed
   * @param done array tracking which rows have been assigned
   * @param row array storing the row mapping
   * @return true if restructuring was successful, false otherwise
   */
  public boolean restructure(int currentRow, boolean[] done, int[] row) {

    if (currentRow == A.length) {
      applyRestructuring(row);
      return true;
    }

    for (int i = 0; i < A.length; i++) {
      if (done[i] || !isDiagonallyDominant(i, currentRow)) {
        continue;
      }
      done[i] = true;
      row[currentRow] = i;
      if (restructure(currentRow + 1, done, row)) {
        return true;
      }
      done[i] = false;
    }
    return false;
  }

  /**
   * Solves the system of linear equations using the Gauss-Seidel method, starting from zero.
   *
   * @return the solution vector as an array of FloatIntervals, or null if the system cannot be
   *     solved or the iteration did not converge (an iterate that has not converged need not hold
   *     the solutions)
   */
  public FloatInterval[] solve() {
    int n = 0;
    FloatInterval[] x = new FloatInterval[b.length];
    FloatInterval[] previousX = new FloatInterval[x.length];
    Arrays.fill(x, new FloatInterval(0.0, 0.0));

    if (!ensureDiagonalDominance()) {
      return null;
    }

    if (DEBUG) {
      debugPrintMatrixSign();
    }

    while (true) {
      performGaussSeidelIteration(x);

      if (DEBUG) {
        debugPrintIteration(n, x);
      }

      if (n == 0) {
        n++;
        copyToPrevious(x, previousX);
        continue;
      }
      n++;
      if (n == maxIterations) {
        return null;
      }

      if (hasConverged(x, previousX)) {
        break;
      }

      copyToPrevious(x, previousX);
    }

    return x;
  }

  /**
   * Narrows a box of the solutions of the system with the interval Gauss-Seidel method. Every
   * update is intersected with the box, so the solutions in the box stay in it whatever the number
   * of iterations.
   *
   * @param box the intervals the solutions are looked for in
   * @return the narrowed box, or null if the system cannot be made diagonally dominant
   * @throws org.jacop.core.FailException when no solution lies in the box
   */
  public FloatInterval[] solve(FloatInterval[] box) {
    if (!ensureDiagonalDominance()) {
      return null;
    }

    FloatInterval[] x = new FloatInterval[box.length];
    for (int i = 0; i < x.length; i++) {
      x[i] = box[i].copy();
    }
    for (int n = 0; n < maxIterations; n++) {
      boolean changed = false;
      for (int i = 0; i < b.length; i++) {
        FloatIntervalDomain w = rowUpdate(i, x);
        double lo = Math.max(x[i].min(), w.min());
        double hi = Math.min(x[i].max(), w.max());
        if (lo > hi) {
          throw Store.failException;
        }
        if (lo != x[i].min() || hi != x[i].max()) {
          changed = true;
          x[i] = new FloatInterval(lo, hi);
        }
      }
      if (!changed) {
        break;
      }
    }
    return x;
  }

  private boolean ensureDiagonalDominance() {
    boolean[] d = new boolean[A.length];
    Arrays.fill(d, false);
    int[] r = new int[A.length];
    boolean dominant = restructure(0, d, r);

    if (!dominant) {
      precondition(A, b);
      d = new boolean[A.length];
      Arrays.fill(d, false);
      r = new int[A.length];
      dominant = restructure(0, d, r);
    }
    return dominant;
  }

  private void debugPrintMatrixSign() {
    log.info("dominant = " + true + " ===================================");
    for (FloatInterval[] floatIntervals : A) {
      for (FloatInterval floatInterval : floatIntervals) {
        if (floatInterval.min() <= 0 && floatInterval.max() >= 0) {
          IO.print("0 ");
        } else if (floatInterval.min() > 0) {
          IO.print("+ ");
        } else if (floatInterval.min() < 0) {
          IO.print("- ");
        } else {
          IO.print("? ");
        }
      }
      log.info("");
    }
  }

  private void performGaussSeidelIteration(FloatInterval[] x) {
    for (int i = 0; i < b.length; i++) {
      FloatIntervalDomain w = rowUpdate(i, x);
      x[i] = new FloatInterval(w.min(), w.max());
    }
  }

  // (b_i - sum of A_ij x_j over j != i) / A_ii
  private FloatIntervalDomain rowUpdate(int i, FloatInterval[] x) {
    FloatIntervalDomain sum = new FloatIntervalDomain(b[i].min(), b[i].max());

    for (int j = 0; j < A[i].length; j++) {
      if (j != i) {
        FloatIntervalDomain v1 =
            FloatDomain.mulBounds(A[i][j].min(), A[i][j].max(), x[j].min(), x[j].max());
        sum = FloatDomain.subBounds(sum.min(), sum.max(), v1.min(), v1.max());
      }
    }

    return FloatDomain.divBounds(sum.min(), sum.max(), A[i][i].min(), A[i][i].max());
  }

  private static void copyToPrevious(FloatInterval[] x, FloatInterval[] previousX) {
    for (int i = 0; i < x.length; i++) {
      previousX[i] = x[i].copy();
    }
  }

  private void debugPrintIteration(int n, FloatInterval[] x) {
    IO.print("iteration " + n + ": {");
    for (int i = 0; i < x.length; i++) {
      if (i == x.length - 1) {
        IO.print(x[i]);
      } else {
        IO.print(x[i] + ", ");
      }
    }
    log.info("}");
  }

  private static boolean hasConverged(FloatInterval[] x, FloatInterval[] previousX) {
    for (int i = 0; i < x.length; i++) {
      if (!x[i].eq(previousX[i])) {
        return false;
      }
    }
    return true;
  }

  void precondition(FloatInterval[][] aa, FloatInterval[] bb) {

    if (DEBUG) {
      log.info("Before preconditioning\n" + this);
    }

    double[][] midPoint = new double[aa.length][aa[0].length];

    for (int i = 0; i < midPoint.length; i++) {
      for (int j = 0; j < midPoint[i].length; j++) {
        midPoint[i][j] = (aa[i][j].min() + aa[i][j].max()) / 2;
      }
    }

    Matrix m = new Matrix(midPoint);

    double[][] inv = m.inverse();

    FloatInterval[][] F = new FloatInterval[aa.length][A[0].length];
    for (int i = 0; i < F.length; i++) {
      for (int j = 0; j < F[0].length; j++) {
        F[i][j] = new FloatInterval(aa[i][j].min(), aa[i][j].max());
      }
    }

    // the system A x = b becomes (inv A) x = inv b: inv multiplies A from the left, as it does b
    FloatIntervalDomain[][] newA = multiply(inv, F);
    FloatInterval[] newB = new FloatInterval[bb.length];
    for (int i = 0; i < newB.length; i++) {
      FloatIntervalDomain sum = new FloatIntervalDomain(0.0, 0.0);
      for (int k = 0; k < bb.length; k++) {
        FloatIntervalDomain p =
            FloatDomain.mulBounds(inv[i][k], inv[i][k], bb[k].min(), bb[k].max());
        sum = FloatDomain.addBounds(sum.min(), sum.max(), p.min(), p.max());
      }
      newB[i] = new FloatInterval(sum.min(), sum.max());
    }

    A = new FloatInterval[newA.length][newA[0].length];
    for (int i = 0; i < newA.length; i++) {
      for (int j = 0; j < newA[i].length; j++) {
        A[i][j] = new FloatInterval(newA[i][j].min(), newA[i][j].max());
      }
    }
    b = newB;

    if (DEBUG) {
      log.info("After preconditioning\n" + this);
    }
  }

  private static FloatIntervalDomain[][] multiply(double[][] m, FloatInterval[][] f) {
    FloatIntervalDomain[][] result = new FloatIntervalDomain[m.length][f[0].length];
    for (int i = 0; i < m.length; i++) {
      for (int j = 0; j < f[0].length; j++) {
        FloatIntervalDomain sum = new FloatIntervalDomain(0.0, 0.0);
        for (int k = 0; k < f.length; k++) {
          FloatIntervalDomain p =
              FloatDomain.mulBounds(m[i][k], m[i][k], f[k][j].min(), f[k][j].max());
          sum = FloatDomain.addBounds(sum.min(), sum.max(), p.min(), p.max());
        }
        result[i][j] = sum;
      }
    }
    return result;
  }

  /**
   * Returns a string representation of the linear system.
   *
   * @return string representation of the system
   */
  @Override
  public String toString() {

    StringBuilder s = new StringBuilder();

    for (int i = 0; i < A.length; i++) {
      for (int j = 0; j < A[i].length; j++) {
        s.append(A[i][j]).append(" ");
      }
      s.append(" = ").append(b[i]).append("\n");
    }

    return s.toString();
  }
}
