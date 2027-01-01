/*
 * LinearFloatRelaxation.java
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
 * preservation of specified reasonable legal notices and author attributions
 * in accordance with Section 7 of the GNU Affero General Public License.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.floats.constraints;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.MathContext;
import java.math.RoundingMode;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.linear.Linear;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.jalp.RevisedDualSimplex;

/**
 * The linear programming relaxation of the linear float constraints of a model, giving a lower
 * bound on a float objective and failing boxes in which the rows have no common point. The rows are
 * the linear constraints over float variables ({@link Linear}, {@link PplusQeqR}, {@link
 * PminusQeqR}, {@link PmulCeqR}, {@link PplusCeqR}, {@link PeqQ}, {@link PlteqQ}, {@link PltQ}); at
 * each call the columns take the bounds of the variables and JaLP's dual simplex ({@link
 * RevisedDualSimplex}) solves min objective from its last basis.
 *
 * <p>The simplex computes in floating point, so neither its objective nor its proof of
 * infeasibility is used as it is. The bound is the safe bound of Neumaier and Shcherbina: for any
 * multipliers y of the rows, {@code c x = y (A x) + (c - y A) x}, and over the box, with {@code A
 * x} in the bounds of the rows, the right side is bounded below by interval arithmetic with outward
 * rounding; y are the duals of the simplex, so the bound is close to the optimum of the relaxation
 * whenever the columns with non-zero reduced cost have finite bounds. A Farkas ray of an infeasible
 * solve is checked the same way: the box fails only when the interval of {@code y A x} over the box
 * misses the interval of {@code y} times the bounds of the rows.
 *
 * <p>A. Neumaier and O. Shcherbina, Safe bounds in linear and mixed-integer linear programming,
 * Mathematical Programming 99 (2004) 283-296.
 *
 * <p>Without it, interval propagation cannot see a combination of rows: on volsay3 (maximise 30a +
 * 40b with 3a + 4b &lt;= 180) every box along the optimal edge looked feasible, and the search
 * could not refute a cost one hundred-thousandth above the optimum.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class LinearFloatRelaxation extends Constraint {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  // bounds beyond this magnitude are infinite for the simplex (they are kept for the safe bound)
  private static final double HUGE = 1e12;

  // multipliers of smaller magnitude are taken as zero: any y gives a valid bound, and a tiny
  // multiplier of a row with an infinite side would make it infinite
  private static final double TINY = 1e-12;

  // whether the products of the model get their envelopes
  private static final boolean PRODUCT_ENVELOPES =
      !"false".equals(System.getProperty("org.jacop.floats.lpProducts"));

  private final FloatVar[] columns;

  // the rows of the last solve: the linear rows first, then the rows of the products for the
  // bounds of that solve
  private int[][] rowColumns;

  private double[][] rowWeights;

  // the doubles around the exact weight of each linear row, which rowWeights only approximates (a
  // row of decimal constants, or one whose repeated variable has weights that add up exactly only
  // as decimals); the bounds take these
  private final double[][] rowWeightLo;

  private final double[][] rowWeightHi;

  private double[] rowLo;

  private double[] rowHi;

  private final int linearRows;

  // the bounds of the columns at this solve, widened by the precision: the propagators accept a box
  // within the precision of their relations, and the relaxation, exact over the reals, is not to be
  // stricter than them
  private final double[] boxLo;

  private final double[] boxHi;

  // the point of the last optimal solve, and the store level of that solve
  private final double[] point;

  private int pointStamp = -1;

  private final Map<FloatVar, Integer> columnOf = new IdentityHashMap<>();

  // the products x * y = z, by column {x, y, z}; x == y for a square
  private final int[][] products;

  private final int objective;

  private final FloatVar cost;

  private final double[] c;

  private RevisedDualSimplex lp;

  private final int pivotLimit;

  private long solves;

  // the work of the simplices this relaxation replaced
  private long replacedWork;

  private long bounds;

  private long failures;

  /**
   * Creates the relaxation of the given rows. Each row is {@code rowLo[i] <= sum rowWeights[i][k]
   * rowVars[i][k] <= rowHi[i]}.
   *
   * @param rowVars the variables of each row
   * @param rowWeights the weights of each row
   * @param rowLo the lower bounds of the rows, or negative infinity
   * @param rowHi the upper bounds of the rows, or positive infinity
   * @param cost the objective, minimised
   */
  public LinearFloatRelaxation(
      FloatVar[][] rowVars, double[][] rowWeights, double[] rowLo, double[] rowHi, FloatVar cost) {
    this(rowVars, rowWeights, rowLo, rowHi, new FloatVar[0][], cost);
  }

  /**
   * Creates the relaxation of the given rows and products. Each row is {@code rowLo[i] <= sum
   * rowWeights[i][k] rowVars[i][k] <= rowHi[i]}; each product {x, y, z} is {@code x * y = z}, which
   * the relaxation replaces by its McCormick envelope over the bounds of x and y at each solve (G.
   * P. McCormick, Computability of global solutions to factorable nonconvex programs: Part I -
   * Convex underestimating problems, Mathematical Programming 10 (1976) 147-175), and a square {x,
   * x, z} by its secant and the tangents at the bounds of x.
   *
   * @param rowVars the variables of each row
   * @param rowWeights the weights of each row
   * @param rowLo the lower bounds of the rows, or negative infinity
   * @param rowHi the upper bounds of the rows, or positive infinity
   * @param products the products {x, y, z}
   * @param cost the objective, minimised
   */
  public LinearFloatRelaxation(
      FloatVar[][] rowVars,
      double[][] rowWeights,
      double[] rowLo,
      double[] rowHi,
      FloatVar[][] products,
      FloatVar cost) {
    this(rowVars, rowWeights, rowWeights, rowWeights, rowLo, rowHi, products, cost);
  }

  // each weight of a row is about its double in weights (which the simplex takes) and lies between
  // its bounds in weightLo and weightHi (which the bounds take)
  private LinearFloatRelaxation(
      FloatVar[][] rowVars,
      double[][] weights,
      double[][] weightLo,
      double[][] weightHi,
      double[] rowLo,
      double[] rowHi,
      FloatVar[][] products,
      FloatVar cost) {
    checkInputForNullness("cost", new Object[] {cost});
    numberId = idNumber.incrementAndGet();
    Map<FloatVar, Integer> index = new IdentityHashMap<>();
    List<FloatVar> cols = new ArrayList<>();
    index.put(cost, 0);
    cols.add(cost);
    int m = rowVars.length;
    this.rowColumns = new int[m][];
    this.rowWeights = new double[m][];
    this.rowWeightLo = new double[m][];
    this.rowWeightHi = new double[m][];
    for (int i = 0; i < m; i++) {
      // merge repeated variables of a row exactly: adding their weights in doubles rounds (1 +
      // 2^-60 - 1 is 0), and a column whose rounded sum was 0 was dropped from the row
      Map<Integer, BigDecimal[]> merged = new LinkedHashMap<>();
      for (int k = 0; k < rowVars[i].length; k++) {
        FloatVar v = rowVars[i][k];
        Integer j = index.get(v);
        if (j == null) {
          j = cols.size();
          index.put(v, j);
          cols.add(v);
        }
        BigDecimal[] w = {exact(weightLo[i][k]), exact(weightHi[i][k]), exact(weights[i][k])};
        merged.merge(
            j, w, (a, b) -> new BigDecimal[] {a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])});
      }
      merged.values().removeIf(w -> w[0].signum() == 0 && w[1].signum() == 0);
      rowColumns[i] = merged.keySet().stream().mapToInt(Integer::intValue).toArray();
      int size = rowColumns[i].length;
      this.rowWeights[i] = new double[size];
      this.rowWeightLo[i] = new double[size];
      this.rowWeightHi[i] = new double[size];
      int k = 0;
      for (BigDecimal[] w : merged.values()) {
        double lo = doubleDown(w[0]);
        double hi = doubleUp(w[1]);
        double nominal = w[2].doubleValue();
        this.rowWeightLo[i][k] = lo;
        this.rowWeightHi[i][k] = hi;
        // a weight whose double sum rounded out of its bounds (1 + 2^-60 - 1 = 0) takes a bound
        this.rowWeights[i][k] = nominal < lo ? lo : Math.min(nominal, hi);
        k++;
      }
    }
    this.products = new int[products.length][3];
    for (int i = 0; i < products.length; i++) {
      for (int k = 0; k < 3; k++) {
        FloatVar v = products[i][k];
        Integer j = index.get(v);
        if (j == null) {
          j = cols.size();
          index.put(v, j);
          cols.add(v);
        }
        this.products[i][k] = j;
      }
    }
    this.linearRows = m;
    this.columns = cols.toArray(new FloatVar[0]);
    this.boxLo = new double[columns.length];
    this.boxHi = new double[columns.length];
    this.point = new double[columns.length];
    for (int j = 0; j < columns.length; j++) {
      columnOf.put(columns[j], j);
    }
    this.rowLo = rowLo.clone();
    this.rowHi = rowHi.clone();
    this.cost = cost;
    this.objective = 0;
    double[] objectiveRow = new double[columns.length];
    objectiveRow[objective] = 1;
    this.c = objectiveRow;
    lp = newSimplex(rowColumns, this.rowWeights, this.rowLo, this.rowHi);
    pivotLimit = 50 * (m + 4 * products.length + columns.length) + 1000;
    queueIndex = 4;
    setScope(columns);
  }

  /**
   * Builds the relaxation of the linear float constraints in the store, or returns null when they
   * do not reach the objective.
   *
   * @param store the store
   * @param cost the objective, minimised
   * @param maxRows the most rows
   * @return the relaxation, not imposed, or null
   */
  public static LinearFloatRelaxation ofModel(Store store, FloatVar cost, int maxRows) {
    List<FloatVar[]> vars = new ArrayList<>();
    List<double[][]> weights = new ArrayList<>();
    List<double[]> sides = new ArrayList<>();
    List<FloatVar[]> products = new ArrayList<>();
    boolean allRows = true;
    for (Constraint c : constraintsOf(store)) {
      allRows &= addRow(c, vars, weights, sides);
      if (PRODUCT_ENVELOPES && c instanceof PmulQeqR p) {
        // SqrtPeqR(x, r) is PmulQeqR(r, r, x)
        products.add(new FloatVar[] {p.p, p.q, p.r});
      }
      if (vars.size() > maxRows) {
        return null;
      }
    }
    boolean reaches = false;
    for (FloatVar[] row : vars) {
      for (FloatVar v : row) {
        reaches |= v == cost;
      }
    }
    // one row: interval propagation of the row already gives what the relaxation would
    if (!reaches || vars.size() + products.size() < 2) {
      return null;
    }
    int m = vars.size();
    double[] lo = new double[m];
    double[] hi = new double[m];
    for (int i = 0; i < m; i++) {
      lo[i] = sides.get(i)[0];
      hi[i] = sides.get(i)[1];
    }
    LinearFloatRelaxation relaxation =
        new LinearFloatRelaxation(
            vars.toArray(new FloatVar[0][]),
            weights.stream().map(w -> w[0]).toArray(double[][]::new),
            weights.stream().map(w -> w[1]).toArray(double[][]::new),
            weights.stream().map(w -> w[2]).toArray(double[][]::new),
            lo,
            hi,
            products.toArray(new FloatVar[0][]),
            cost);
    relaxation.linearModel = allRows && products.isEmpty();
    return relaxation;
  }

  /**
   * Tells whether the relaxation is the whole model over the float variables: every constraint on
   * them is one of its rows and none is a product. Its optimum is then the optimum of the model,
   * within the tolerance of the simplex, and its point is a solution whenever it is in the domains.
   *
   * @return true if every constraint of the float variables is a linear row of the relaxation
   */
  public boolean isLinearModel() {
    return linearModel;
  }

  private static Set<Constraint> constraintsOf(Store store) {
    Set<Constraint> constraints = new LinkedHashSet<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof FloatVar) {
        constraints.addAll(store.vars[i].dom().constraints());
      }
    }
    for (Var v : store.variablesHashMap.values()) {
      if (v instanceof FloatVar) {
        constraints.addAll(v.dom().constraints());
      }
    }
    return constraints;
  }

  // adds the row of a constraint, its weights as {doubles, lower bounds, upper bounds}, and tells
  // whether it had one
  private static boolean addRow(
      Constraint c, List<FloatVar[]> vars, List<double[][]> weights, List<double[]> sides) {
    double inf = Double.POSITIVE_INFINITY;
    switch (c) {
      case Linear l -> {
        double lo;
        double hi;
        switch (l.relationType) {
          case Linear.EQ -> {
            lo = l.sumLow();
            hi = l.sumHigh();
          }
          case Linear.LE, Linear.LT -> {
            lo = -inf;
            hi = l.sumHigh();
          }
          case Linear.GE, Linear.GT -> {
            lo = l.sumLow();
            hi = inf;
          }
          default -> {
            return false;
          }
        }
        // the weights of a row of decimal constants, or one that repeats a variable, are the
        // decimals they stand for, which l.weights only rounds
        int n = l.list.length;
        double[][] w = new double[3][n];
        for (int k = 0; k < n; k++) {
          w[0][k] = l.weights[k];
          w[1][k] = l.weightLow(k);
          w[2][k] = l.weightHigh(k);
        }
        vars.add(l.list.clone());
        weights.add(w);
        sides.add(new double[] {lo, hi});
      }
      case PplusQeqR p -> {
        vars.add(new FloatVar[] {p.p, p.q, p.r});
        weights.add(exactWeights(1, 1, -1));
        sides.add(new double[] {0, 0});
      }
      case PmulCeqR p -> {
        vars.add(new FloatVar[] {p.p, p.r});
        weights.add(exactWeights(p.c, -1));
        sides.add(new double[] {0, 0});
      }
      case PplusCeqR p -> {
        vars.add(new FloatVar[] {p.p, p.r});
        weights.add(exactWeights(1, -1));
        sides.add(new double[] {-p.c, -p.c});
      }
      default -> {
        // not linear, or not a row of float variables
        return false;
      }
    }
    return true;
  }

  // weights that are their own doubles and bounds
  private static double[][] exactWeights(double... w) {
    return new double[][] {w, w, w};
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  // solves without a bound or a failure after which the relaxation stops: on arbitrage_loops5 it
  // solved 4 million times for nothing
  private static final int USELESS = 200;

  private boolean off;

  // every constraint of the float variables is a linear row (isLinearModel)
  private boolean linearModel;

  // the optimum of the rows over the domains before any decision, with every domain end beyond
  // HUGE taken as infinite, when a point of it is checked to be a solution (rootSolve)
  private double rootBound = Double.NEGATIVE_INFINITY;

  // the cost of the point of that optimum
  private double rootCost = Double.POSITIVE_INFINITY;

  // whether consistency was called: the first call is at the root of the search
  private boolean called;

  @Override
  public void consistency(Store store) {
    boolean root = !called;
    called = true;
    if (off) {
      return;
    }
    if (solves >= USELESS && bounds + failures == 0) {
      off = true;
      return;
    }
    if (fixed()) {
      return;
    }
    if (root && linearModel) {
      rootSolve();
    }
    int n = columns.length;
    for (int j = 0; j < n; j++) {
      FloatVar v = columns[j];
      boxLo[j] = Math.nextDown(v.min() - FloatDomain.epsilon(v.min()));
      boxHi[j] = Math.nextUp(v.max() + FloatDomain.epsilon(v.max()));
    }
    if (products.length > 0 && !envelope()) {
      return;
    }
    for (int j = 0; j < n; j++) {
      double lo = boxLo[j];
      double hi = boxHi[j];
      lp.setBounds(
          j, lo < -HUGE ? Double.NEGATIVE_INFINITY : lo, hi > HUGE ? Double.POSITIVE_INFINITY : hi);
    }
    solves++;
    int status = lp.solve(pivotLimit);
    if (status == RevisedDualSimplex.INFEASIBLE) {
      if (infeasible(lp.farkas())) {
        failures++;
        if (root) {
          rootInfeasibleWithoutRange = infeasibleWithoutRange(lp.farkas());
        }
        throw Store.failException;
      }
      return;
    }
    if (status != RevisedDualSimplex.OPTIMAL) {
      return;
    }
    for (int j = 0; j < n; j++) {
      point[j] = lp.value(j);
    }
    pointStamp = store.level;
    double bound = safeBound(lp.duals());
    if (bound > cost.min()) {
      bounds++;
      cost.domain.inMin(store.level, cost, bound);
    }
  }

  // the rows of the linear constraints and the envelopes of the products over the current bounds,
  // in a new simplex; false when no product has finite bounds
  private boolean envelope() {
    int m = linearRows;
    List<int[]> cols = new ArrayList<>();
    List<double[]> ws = new ArrayList<>();
    List<double[]> sides = new ArrayList<>();
    double inf = Double.POSITIVE_INFINITY;
    for (int[] t : products) {
      double a = boxLo[t[0]];
      double b = boxHi[t[0]];
      double cc = boxLo[t[1]];
      double d = boxHi[t[1]];
      if (!finite(a) || !finite(b) || !finite(cc) || !finite(d)) {
        continue;
      }
      int x = t[0];
      int y = t[1];
      int z = t[2];
      if (z == x || z == y) {
        continue;
      }
      if (x == y) {
        // (x - a)(x - b) <= 0: z - s x <= -ab, with s = a + b rounded; the error of s times |x|
        // goes to the side
        double sum = a + b;
        double err = 2 * Math.ulp(sum) * Math.max(Math.abs(a), Math.abs(b));
        cols.add(new int[] {z, x});
        ws.add(new double[] {1, -sum});
        sides.add(new double[] {-inf, up(up(-mulDown(a, b)) + err)});
        // (x - a)^2 >= 0 and (x - b)^2 >= 0: z - 2a x >= -a^2, z - 2b x >= -b^2
        for (double e : new double[] {a, b}) {
          cols.add(new int[] {z, x});
          ws.add(new double[] {1, -2 * e});
          sides.add(new double[] {down(-mulUp(e, e)), inf});
        }
        continue;
      }
      // (x - a)(y - c) >= 0: z - c x - a y >= -ac, and the three others
      cols.add(new int[] {z, x, y});
      ws.add(new double[] {1, -cc, -a});
      sides.add(new double[] {down(-mulUp(a, cc)), inf});
      cols.add(new int[] {z, x, y});
      ws.add(new double[] {1, -d, -b});
      sides.add(new double[] {down(-mulUp(b, d)), inf});
      cols.add(new int[] {z, x, y});
      ws.add(new double[] {1, -d, -a});
      sides.add(new double[] {-inf, up(-mulDown(a, d))});
      cols.add(new int[] {z, x, y});
      ws.add(new double[] {1, -cc, -b});
      sides.add(new double[] {-inf, up(-mulDown(b, cc))});
    }
    if (cols.isEmpty() && m == 0) {
      return false;
    }
    int total = m + cols.size();
    int[][] rc = Arrays.copyOf(rowColumns, total);
    double[][] rw = Arrays.copyOf(rowWeights, total);
    double[] lo = Arrays.copyOf(rowLo, total);
    double[] hi = Arrays.copyOf(rowHi, total);
    for (int k = 0; k < cols.size(); k++) {
      rc[m + k] = cols.get(k);
      rw[m + k] = ws.get(k);
      lo[m + k] = sides.get(k)[0];
      hi[m + k] = sides.get(k)[1];
    }
    rowColumns = rc;
    rowWeights = rw;
    rowLo = lo;
    rowHi = hi;
    replacedWork += lp == null ? 0 : lp.work();
    lp = newSimplex(rc, rw, lo, hi);
    return true;
  }

  // a box of variables all fixed to the precision is a solution of the propagators, which need not
  // hold a real point: the relaxation, exact over the reals, would fail the solution when the
  // search
  // assigns it (ex2_1_1, whose float_search precision 1e-6 lets a box cost 2.5e-6 below the
  // optimum)
  private boolean fixed() {
    for (FloatVar v : columns) {
      if (!v.singleton()) {
        return false;
      }
    }
    return true;
  }

  // a simplex that removes its cost perturbation before it returns: the perturbed duals (1.0000026
  // for 1) cost the bound 2.6e-6 times the width of each column
  private RevisedDualSimplex newSimplex(int[][] rc, double[][] rw, double[] lo, double[] hi) {
    RevisedDualSimplex simplex = new RevisedDualSimplex(rc, rw, lo, hi, c, true);
    simplex.setExact(true);
    return simplex;
  }

  // the exact value of a weight; an infinite one, which no row has, as the largest double
  private static BigDecimal exact(double w) {
    if (Double.isNaN(w)) {
      throw new IllegalArgumentException("LinearFloatRelaxation has a weight that is not a number");
    }
    double finite = Math.max(-Double.MAX_VALUE, Math.min(Double.MAX_VALUE, w));
    return new BigDecimal(finite); // NOSONAR the exact binary value is intended
  }

  // the largest double not above d
  private static double doubleDown(BigDecimal d) {
    double v = d.doubleValue();
    if (Double.isInfinite(v)) {
      return v > 0 ? Double.MAX_VALUE : v;
    }
    BigDecimal exactV = new BigDecimal(v); // NOSONAR the exact binary value is intended
    return exactV.compareTo(d) > 0 ? Math.nextDown(v) : v;
  }

  // the smallest double not below d
  private static double doubleUp(BigDecimal d) {
    double v = d.doubleValue();
    if (Double.isInfinite(v)) {
      return v < 0 ? -Double.MAX_VALUE : v;
    }
    BigDecimal exactV = new BigDecimal(v); // NOSONAR the exact binary value is intended
    return exactV.compareTo(d) < 0 ? Math.nextUp(v) : v;
  }

  private static boolean finite(double v) {
    return v >= -HUGE && v <= HUGE;
  }

  private static double down(double v) {
    return Double.isInfinite(v) ? v : Math.nextDown(v);
  }

  private static double up(double v) {
    return Double.isInfinite(v) ? v : Math.nextUp(v);
  }

  // the bounds of the weight at k of row i: the envelope rows that follow the linear rows have
  // exact weights
  private double weightLo(int i, int k) {
    return i < linearRows ? rowWeightLo[i][k] : rowWeights[i][k];
  }

  private double weightHi(int i, int k) {
    return i < linearRows ? rowWeightHi[i][k] : rowWeights[i][k];
  }

  // the Neumaier-Shcherbina bound on the objective over the box for the multipliers y
  private double safeBound(double[] y) {
    int n = columns.length;
    double[] rLo = new double[n];
    double[] rHi = new double[n];
    double bound = paddedSafeBound(y, rLo, rHi);
    if (wideColumnsCancel(rLo, rHi, false)) {
      for (Scaled m : multipliers(y)) {
        bound = Math.max(bound, exactSafeBound(m, boxLo, boxHi));
      }
    }
    return bound;
  }

  // The tolerance within which the point of rootSolve must satisfy the rows and the domains: each
  // variable and each side may move by JaCoP's default float precision 1e-11, an absolute amount.
  // The point is checked in exact arithmetic, so no rounding needs room. It does not follow the
  // precision of the store, which under -f is the float_search precision and would admit points
  // far from any solution, nor the magnitude of the values, which the simplex may choose large and
  // cancelling: x0 = -999999 and x1 = 1e6 held x0 + x1 + x2 in [1 + 1e-8, 1] within a relative
  // 1e-14, and with a move by the ulp of each value x0 = 1e9 and x1 = -999999999 held x0 + x1 + x2
  // >= 1.00000001 (ulp(1e9) = 1.2e-7).
  private static final double ROOT_TOLERANCE = FloatDomain.DEFAULT_PRECISION;

  // Solves the rows over the domains before any decision, not widened (the boxes of consistency
  // are widened by the precision, which under -f is the float_search precision: the constants 0.4
  // of x1 - x0 = 0.4 became [0.39, 0.41] and the bound 4.11 for the optimum 4), with
  // every end beyond HUGE, such as the end of JaCoP's float range that caps a var float without
  // bounds, taken as infinite. When the optimum has a point within HUGE that satisfies every row
  // and domain in exact arithmetic within ROOT_TOLERANCE, rootCost becomes its cost and rootBound
  // the bound of the multipliers in exact arithmetic.
  private void rootSolve() {
    int n = columns.length;
    double[] lo = new double[n];
    double[] hi = new double[n];
    for (int j = 0; j < n; j++) {
      FloatVar v = columns[j];
      lo[j] = v.min();
      hi[j] = v.max();
      if (lo[j] < -HUGE) {
        lo[j] = Double.NEGATIVE_INFINITY;
      }
      if (hi[j] > HUGE) {
        hi[j] = Double.POSITIVE_INFINITY;
      }
      lp.setBounds(j, lo[j], hi[j]);
    }
    if (lp.solve(pivotLimit) != RevisedDualSimplex.OPTIMAL) {
      return;
    }
    double[] p = new double[n];
    for (int j = 0; j < n; j++) {
      p[j] = lp.value(j);
      if (!finite(p[j])) {
        return;
      }
    }
    // the point of the simplex, or else the vertex it stands for, solved exactly: the simplex
    // leaves errors of about 1e-11 relative (x0 = 6.888888888791875 for 62 / 9)
    ExactPoint q = ExactPoint.of(p);
    if (!holds(q)) {
      q = vertex(p, lo, hi, 1e-9);
      if (q == null || !holds(q)) {
        // a basic column within 1e-9 relative of a bound that root propagation rounded outwards
        // is not at that bound (x1 = obj - x2 with obj = -1e11 at its bound): only the columns
        // exactly at a bound take it
        q = vertex(p, lo, hi, 0);
        if (q == null || !holds(q)) {
          return;
        }
      }
    }
    double[] y = lp.duals();
    double bound = Double.NEGATIVE_INFINITY;
    for (Scaled m : multipliers(y)) {
      bound = Math.max(bound, exactSafeBound(m, lo, hi));
    }
    rootBound = bound;
    rootCost =
        doubleUp(q.num()[objective].divide(q.den(), new MathContext(40, RoundingMode.CEILING)));
  }

  // a point num / den, with den > 0
  private record ExactPoint(BigDecimal[] num, BigDecimal den) {

    @Override
    public boolean equals(Object o) {
      return o instanceof ExactPoint p && Arrays.equals(num, p.num) && den.equals(p.den);
    }

    @Override
    public int hashCode() {
      return 31 * Arrays.hashCode(num) + den.hashCode();
    }

    @Override
    public String toString() {
      return "ExactPoint[" + Arrays.toString(num) + ", " + den + "]";
    }

    static ExactPoint of(double[] p) {
      BigDecimal[] num = new BigDecimal[p.length];
      for (int j = 0; j < p.length; j++) {
        num[j] = exact(p[j]);
      }
      return new ExactPoint(num, BigDecimal.ONE);
    }

    double value(int j) {
      return num[j].divide(den, MathContext.DECIMAL64).doubleValue();
    }
  }

  // whether q lies within HUGE and satisfies every domain and row within ROOT_TOLERANCE
  private boolean holds(ExactPoint q) {
    BigDecimal tol = exact(ROOT_TOLERANCE);
    for (int j = 0; j < columns.length; j++) {
      if (!finite(q.value(j))
          || q.num()[j].compareTo(exact(columns[j].min()).subtract(tol).multiply(q.den())) < 0
          || q.num()[j].compareTo(exact(columns[j].max()).add(tol).multiply(q.den())) > 0) {
        return false;
      }
    }
    for (int i = 0; i < linearRows; i++) {
      if (!rowHolds(i, q)) {
        return false;
      }
    }
    return true;
  }

  // whether row i holds at q in exact arithmetic for every weight within its bounds, once each
  // variable and the side move by ROOT_TOLERANCE
  private boolean rowHolds(int i, ExactPoint q) {
    BigDecimal tol = exact(ROOT_TOLERANCE);
    BigDecimal sumLo = BigDecimal.ZERO;
    BigDecimal sumHi = BigDecimal.ZERO;
    BigDecimal slack = tol;
    for (int k = 0; k < rowColumns[i].length; k++) {
      int j = rowColumns[i][k];
      BigDecimal t1 = q.num()[j].multiply(exact(weightLo(i, k)));
      BigDecimal t2 = q.num()[j].multiply(exact(weightHi(i, k)));
      sumLo = sumLo.add(t1.min(t2));
      sumHi = sumHi.add(t1.max(t2));
      slack =
          slack.add(
              exact(Math.max(Math.abs(weightLo(i, k)), Math.abs(weightHi(i, k)))).multiply(tol));
    }
    BigDecimal d = q.den();
    return (Double.isInfinite(rowLo[i])
            || sumLo.compareTo(exact(rowLo[i]).subtract(slack).multiply(d)) >= 0)
        && (Double.isInfinite(rowHi[i])
            || sumHi.compareTo(exact(rowHi[i]).add(slack).multiply(d)) <= 0);
  }

  // The most columns, and half the most tight rows, of a vertex solved exactly, and the most bits
  // of a numerator or denominator during its elimination. The elimination runs inside the first
  // consistency, and its fractions grow with every pivot: forced on 55 dense columns with decimal
  // weights it took 26 s (denominators of 3,398 bits), on 58 with dyadic ones 2.9 s; within these
  // bounds at most about 0.3 s. A vertex not solved within them leaves the root bound and cost
  // unset, so it costs only the claim.
  private static final int MAX_VERTEX_COLUMNS = 30;

  private static final int MAX_VERTEX_BITS = 512;

  // The vertex that the point p of the simplex stands for, in exact arithmetic: the columns at a
  // bound of lo, hi within a relative snap take that bound, the rows within a relative 1e-7 of a
  // side are tight, and the other columns solve those rows with their weights as doubles; a column
  // that they do not determine keeps its value in p. Null when there are too many columns or tight
  // rows, or the fractions grow too large. The caller checks the vertex against every row, also
  // those it does not satisfy.
  private ExactPoint vertex(double[] p, double[] lo, double[] hi, double snap) {
    int n = columns.length;
    BigInteger[][] value = new BigInteger[n][];
    List<Integer> free = new ArrayList<>();
    for (int j = 0; j < n; j++) {
      double tol = snap * Math.max(1, Math.abs(p[j]));
      if (Double.isFinite(lo[j]) && Math.abs(p[j] - lo[j]) <= tol) {
        value[j] = exactFraction(lo[j]);
      } else if (Double.isFinite(hi[j]) && Math.abs(p[j] - hi[j]) <= tol) {
        value[j] = exactFraction(hi[j]);
      } else {
        free.add(j);
      }
    }
    if (free.size() > MAX_VERTEX_COLUMNS) {
      return null;
    }
    int u = free.size();
    int[] position = new int[n];
    Arrays.fill(position, -1);
    for (int c = 0; c < u; c++) {
      position[free.get(c)] = c;
    }
    // the tight rows over the free columns, the side last
    List<BigInteger[][]> eqs = new ArrayList<>();
    for (int i = 0; i < linearRows; i++) {
      double act = 0;
      double scale = 1;
      for (int k = 0; k < rowColumns[i].length; k++) {
        double t = rowWeights[i][k] * p[rowColumns[i][k]];
        act += t;
        scale = Math.max(scale, Math.abs(t));
      }
      double side;
      if (Double.isFinite(rowLo[i]) && Math.abs(act - rowLo[i]) <= 1e-7 * scale) {
        side = rowLo[i];
      } else if (Double.isFinite(rowHi[i]) && Math.abs(act - rowHi[i]) <= 1e-7 * scale) {
        side = rowHi[i];
      } else {
        continue;
      }
      BigInteger[][] e = new BigInteger[u + 1][];
      for (int c = 0; c <= u; c++) {
        e[c] = ZERO_FRACTION;
      }
      e[u] = exactFraction(side);
      for (int k = 0; k < rowColumns[i].length; k++) {
        int j = rowColumns[i][k];
        BigInteger[] w = exactFraction(rowWeights[i][k]);
        if (position[j] >= 0) {
          e[position[j]] = add(e[position[j]], w);
        } else {
          e[u] = add(e[u], negate(multiply(w, value[j])));
        }
      }
      eqs.add(e);
      if (eqs.size() > 2 * MAX_VERTEX_COLUMNS) {
        return null;
      }
    }
    // Gauss-Jordan elimination
    int[] pivotRow = new int[u];
    Arrays.fill(pivotRow, -1);
    boolean[] used = new boolean[eqs.size()];
    for (int c = 0; c < u; c++) {
      int r = -1;
      for (int e = 0; e < eqs.size() && r < 0; e++) {
        if (!used[e] && eqs.get(e)[c][0].signum() != 0) {
          r = e;
        }
      }
      if (r < 0) {
        continue;
      }
      used[r] = true;
      pivotRow[c] = r;
      BigInteger[][] pr = eqs.get(r);
      BigInteger[] inv = invert(pr[c]);
      for (int c2 = 0; c2 <= u; c2++) {
        pr[c2] = multiply(pr[c2], inv);
      }
      for (int e = 0; e < eqs.size(); e++) {
        BigInteger[][] row = eqs.get(e);
        if (e != r && row[c][0].signum() != 0) {
          BigInteger[] f = row[c];
          for (int c2 = 0; c2 <= u; c2++) {
            row[c2] = add(row[c2], negate(multiply(f, pr[c2])));
            if (row[c2][0].bitLength() > MAX_VERTEX_BITS
                || row[c2][1].bitLength() > MAX_VERTEX_BITS) {
              return null;
            }
          }
        }
      }
    }
    // a column without a pivot keeps its value in p; the others follow from their rows
    for (int c = 0; c < u; c++) {
      if (pivotRow[c] < 0) {
        value[free.get(c)] = exactFraction(p[free.get(c)]);
      }
    }
    for (int c = 0; c < u; c++) {
      if (pivotRow[c] >= 0) {
        BigInteger[][] row = eqs.get(pivotRow[c]);
        BigInteger[] v = row[u];
        for (int c2 = 0; c2 < u; c2++) {
          if (pivotRow[c2] < 0 && row[c2][0].signum() != 0) {
            v = add(v, negate(multiply(row[c2], value[free.get(c2)])));
          }
        }
        value[free.get(c)] = v;
      }
    }
    BigInteger den = BigInteger.ONE;
    for (BigInteger[] v : value) {
      den = den.divide(den.gcd(v[1])).multiply(v[1]);
    }
    BigDecimal[] num = new BigDecimal[n];
    for (int j = 0; j < n; j++) {
      num[j] = new BigDecimal(value[j][0].multiply(den.divide(value[j][1])));
    }
    return new ExactPoint(num, new BigDecimal(den));
  }

  private static final BigInteger[] ZERO_FRACTION = {BigInteger.ZERO, BigInteger.ONE};

  // the exact value of a finite double as {numerator, denominator > 0} in lowest terms
  private static BigInteger[] exactFraction(double v) {
    BigDecimal d = exact(v);
    BigInteger num = d.unscaledValue();
    BigInteger den = BigInteger.ONE;
    if (d.scale() > 0) {
      den = BigInteger.TEN.pow(d.scale());
    } else {
      num = num.multiply(BigInteger.TEN.pow(-d.scale()));
    }
    return reduce(num, den);
  }

  private static BigInteger[] reduce(BigInteger num, BigInteger den) {
    if (den.signum() < 0) {
      num = num.negate();
      den = den.negate();
    }
    BigInteger g = num.gcd(den);
    return g.signum() == 0 || g.equals(BigInteger.ONE)
        ? new BigInteger[] {num, den}
        : new BigInteger[] {num.divide(g), den.divide(g)};
  }

  private static BigInteger[] add(BigInteger[] a, BigInteger[] b) {
    return reduce(a[0].multiply(b[1]).add(b[0].multiply(a[1])), a[1].multiply(b[1]));
  }

  private static BigInteger[] multiply(BigInteger[] a, BigInteger[] b) {
    return reduce(a[0].multiply(b[0]), a[1].multiply(b[1]));
  }

  private static BigInteger[] negate(BigInteger[] a) {
    return new BigInteger[] {a[0].negate(), a[1]};
  }

  private static BigInteger[] invert(BigInteger[] a) {
    return reduce(a[1], a[0]);
  }

  /**
   * Returns a lower bound of the cost over the domains before any decision in which every bound
   * beyond 1e12 in magnitude, such as the end of JaCoP's float range that caps a var float declared
   * without bounds, is taken as infinite; minus infinity unless the optimum of the rows over that
   * box has a point within 1e12 that satisfies every row and domain in exact arithmetic within
   * JaCoP's default float precision (see {@link #rootCost()}). With {@link #isLinearModel()} the
   * model is then feasible, and its optimum lies between this bound and the root cost, whatever
   * values the variables at the end of the range take: that point is optimal over the rows and the
   * box, and a bound derived from the end of the range that it reached would need a variable there.
   *
   * @return the lower bound of the cost, or minus infinity
   */
  public double rootBound() {
    return rootBound;
  }

  /**
   * Returns the cost of the point of {@link #rootBound()}, a solution of the rows and the domains
   * within JaCoP's default float precision, or plus infinity when there is none.
   *
   * @return the cost of the point of the root optimum, or plus infinity
   */
  public double rootCost() {
    return rootCost;
  }

  private double paddedSafeBound(double[] y, double[] rLo, double[] rHi) {
    int n = columns.length;
    rLo[objective] = 1;
    rHi[objective] = 1;
    double bound = 0;
    for (int i = 0; i < y.length; i++) {
      double yi = Math.abs(y[i]) < TINY ? 0 : y[i];
      if (yi == 0) {
        continue;
      }
      // y_i times the row side it can reach: c x = y A x + (c - y A) x with A x in the row bounds
      double side = yi > 0 ? mulDown(yi, rowLo[i]) : mulDown(yi, rowHi[i]);
      if (side == Double.NEGATIVE_INFINITY) {
        return Double.NEGATIVE_INFINITY;
      }
      bound = Math.nextDown(bound + side);
      for (int k = 0; k < rowColumns[i].length; k++) {
        int j = rowColumns[i][k];
        double t1 = yi * weightLo(i, k);
        double t2 = yi * weightHi(i, k);
        // r_j = c_j - sum y_i a_ij
        rLo[j] = Math.nextDown(rLo[j] - Math.max(Math.nextUp(t1), Math.nextUp(t2)));
        rHi[j] = Math.nextUp(rHi[j] - Math.min(Math.nextDown(t1), Math.nextDown(t2)));
      }
    }
    for (int j = 0; j < n; j++) {
      double low = intervalProductMin(rLo[j], rHi[j], boxLo[j], boxHi[j]);
      if (low == Double.NEGATIVE_INFINITY || Double.isNaN(low)) {
        return Double.NEGATIVE_INFINITY;
      }
      bound = Math.nextDown(bound + low);
    }
    return bound;
  }

  // whether the Farkas ray y proves that y (A x) = y s has no solution with x in the box and s in
  // the bounds of the rows
  private boolean infeasible(double[] y) {
    int n = columns.length;
    double[] gLo = new double[n];
    double[] gHi = new double[n];
    if (paddedInfeasible(y, gLo, gHi)) {
      return true;
    }
    if (wideColumnsCancel(gLo, gHi, true)) {
      for (Scaled m : multipliers(y)) {
        if (exactInfeasible(m)) {
          return true;
        }
      }
    }
    return false;
  }

  private boolean paddedInfeasible(double[] y, double[] gLo, double[] gHi) {
    int n = columns.length;
    double sLo = 0;
    double sHi = 0;
    for (int i = 0; i < y.length; i++) {
      double yi = Math.abs(y[i]) < TINY ? 0 : y[i];
      if (yi == 0) {
        continue;
      }
      double a = mulDown(yi, yi > 0 ? rowLo[i] : rowHi[i]);
      double b = mulUp(yi, yi > 0 ? rowHi[i] : rowLo[i]);
      sLo = Math.nextDown(sLo + a);
      sHi = Math.nextUp(sHi + b);
      for (int k = 0; k < rowColumns[i].length; k++) {
        int j = rowColumns[i][k];
        double t1 = yi * weightLo(i, k);
        double t2 = yi * weightHi(i, k);
        gLo[j] = Math.nextDown(gLo[j] + Math.min(Math.nextDown(t1), Math.nextDown(t2)));
        gHi[j] = Math.nextUp(gHi[j] + Math.max(Math.nextUp(t1), Math.nextUp(t2)));
      }
    }
    double xLo = 0;
    double xHi = 0;
    for (int j = 0; j < n; j++) {
      double lo = boxLo[j];
      double hi = boxHi[j];
      xLo = Math.nextDown(xLo + intervalProductMin(gLo[j], gHi[j], lo, hi));
      xHi = Math.nextUp(xHi - intervalProductMin(-gHi[j], -gLo[j], lo, hi));
    }
    if (Double.isNaN(xLo) || Double.isNaN(xHi) || Double.isNaN(sLo) || Double.isNaN(sHi)) {
      return false;
    }
    return xHi < sLo || xLo > sHi;
  }

  // A column whose box reaches beyond HUGE, as the range 1e150 of a var float without bounds: the
  // bounds above pad each step by an ulp, so a column whose rows cancel (x0 - 2 x1 in two rows)
  // keeps a reduced cost of about 1e-16 instead of 0, which times the box made the bound and the
  // Farkas proof worthless, and the search then reached solutions that hold only by cancellation
  // at the end of the range (minimize -0.5 x0 + x1 - x2 over rows in x1 - 0.5 x0, optimum -7,
  // printed -24 with x0 = -1e150). For such boxes the bound is also taken in exact arithmetic, with
  // the multipliers as the simplex gives them and as the nearby fractions of small denominators
  // that cancel such columns exactly; any multipliers give a valid bound. That is done only when
  // some column takes a term beyond HUGE from its box (below it, or for the Farkas test on either
  // side) and every such column has a padded coefficient within CANCEL of 0.
  private boolean wideColumnsCancel(double[] lo, double[] hi, boolean bothSides) {
    boolean padded = false;
    for (int j = 0; j < columns.length; j++) {
      if (intervalProductMin(lo[j], hi[j], boxLo[j], boxHi[j]) < -HUGE
          || bothSides && intervalProductMin(-hi[j], -lo[j], boxLo[j], boxHi[j]) < -HUGE) {
        if (lo[j] < -CANCEL || hi[j] > CANCEL) {
          return false;
        }
        padded = true;
      }
    }
    return padded;
  }

  // the coefficient of a wide column that may be 0 in exact arithmetic
  private static final double CANCEL = 1e-6;

  // multipliers y = ys / d with ys exact and d > 0
  private record Scaled(BigDecimal[] ys, BigDecimal d) {
    @Override
    public boolean equals(Object o) {
      return o instanceof Scaled p && Arrays.equals(ys, p.ys) && d.equals(p.d);
    }

    @Override
    public int hashCode() {
      return 31 * Arrays.hashCode(ys) + d.hashCode();
    }

    @Override
    public String toString() {
      return "Scaled[" + Arrays.toString(ys) + ", " + d + "]";
    }
  }

  private static final long MAX_DENOMINATOR = 1_000_000;

  private static List<Scaled> multipliers(double[] y) {
    List<Scaled> list = new ArrayList<>(2);
    for (double v : y) {
      if (!Double.isFinite(v)) {
        // no exact value: the padded bound and test stand alone
        return list;
      }
    }
    BigDecimal[] ys = new BigDecimal[y.length];
    for (int i = 0; i < y.length; i++) {
      ys[i] = Math.abs(y[i]) < TINY ? BigDecimal.ZERO : exact(y[i]);
    }
    list.add(new Scaled(ys, BigDecimal.ONE));
    long[] num = new long[y.length];
    long[] den = new long[y.length];
    BigInteger lcm = BigInteger.ONE;
    for (int i = 0; i < y.length; i++) {
      if (ys[i].signum() == 0) {
        den[i] = 1;
        continue;
      }
      long[] f = fraction(y[i]);
      if (f == null) {
        return list;
      }
      num[i] = f[0];
      den[i] = f[1];
      BigInteger q = BigInteger.valueOf(f[1]);
      lcm = lcm.divide(lcm.gcd(q)).multiply(q);
      if (lcm.bitLength() > 62) {
        return list;
      }
    }
    BigDecimal[] scaled = new BigDecimal[y.length];
    long d = lcm.longValue();
    for (int i = 0; i < y.length; i++) {
      scaled[i] = BigDecimal.valueOf(num[i]).multiply(BigDecimal.valueOf(d / den[i]));
    }
    list.add(new Scaled(scaled, BigDecimal.valueOf(d)));
    return list;
  }

  // a fraction {p, q} with q at most MAX_DENOMINATOR within 1e-9 of v, relative, or null
  private static long[] fraction(double v) {
    double x = Math.abs(v);
    long h0 = 0;
    long h1 = 1;
    long k0 = 1;
    long k1 = 0;
    double r = x;
    for (int it = 0; it < 40; it++) {
      double a = Math.floor(r);
      if (a > 1e9) {
        return null;
      }
      long ai = (long) a;
      long h2 = ai * h1 + h0;
      long k2 = ai * k1 + k0;
      if (k2 > MAX_DENOMINATOR || h2 > 1e15) {
        return null;
      }
      h0 = h1;
      h1 = h2;
      k0 = k1;
      k1 = k2;
      if (Math.abs((double) h1 / k1 - x) <= 1e-9 * x) {
        return new long[] {v < 0 ? -h1 : h1, k1};
      }
      double f = r - a;
      if (f == 0) {
        return null;
      }
      r = 1 / f;
    }
    return null;
  }

  // the exact lowest product of an interval and a box, null for minus infinity; 0 times an
  // infinite end is 0
  private static BigDecimal exactMin(BigDecimal lo, BigDecimal hi, double bLo, double bHi) {
    BigDecimal min = null;
    for (BigDecimal r : new BigDecimal[] {lo, hi}) {
      for (double b : new double[] {bLo, bHi}) {
        BigDecimal p;
        if (r.signum() == 0) {
          p = BigDecimal.ZERO;
        } else if (Double.isInfinite(b)) {
          if (r.signum() * (b < 0 ? -1 : 1) < 0) {
            return null;
          }
          continue;
        } else {
          p = r.multiply(exact(b));
        }
        min = min == null ? p : min.min(p);
      }
    }
    return min;
  }

  // the Neumaier-Shcherbina bound of paddedSafeBound in exact arithmetic over the box lo, hi,
  // rounded down once
  private double exactSafeBound(Scaled m, double[] lo, double[] hi) {
    int n = columns.length;
    BigDecimal[] rLo = new BigDecimal[n];
    BigDecimal[] rHi = new BigDecimal[n];
    Arrays.fill(rLo, BigDecimal.ZERO);
    Arrays.fill(rHi, BigDecimal.ZERO);
    rLo[objective] = m.d();
    rHi[objective] = m.d();
    BigDecimal bound = BigDecimal.ZERO;
    for (int i = 0; i < m.ys().length; i++) {
      BigDecimal yi = m.ys()[i];
      if (yi.signum() == 0) {
        continue;
      }
      double side = yi.signum() > 0 ? rowLo[i] : rowHi[i];
      if (Double.isInfinite(side)) {
        return Double.NEGATIVE_INFINITY;
      }
      bound = bound.add(yi.multiply(exact(side)));
      for (int k = 0; k < rowColumns[i].length; k++) {
        int j = rowColumns[i][k];
        BigDecimal t1 = yi.multiply(exact(weightLo(i, k)));
        BigDecimal t2 = yi.multiply(exact(weightHi(i, k)));
        rLo[j] = rLo[j].subtract(t1.max(t2));
        rHi[j] = rHi[j].subtract(t1.min(t2));
      }
    }
    for (int j = 0; j < n; j++) {
      BigDecimal low = exactMin(rLo[j], rHi[j], lo[j], hi[j]);
      if (low == null) {
        return Double.NEGATIVE_INFINITY;
      }
      bound = bound.add(low);
    }
    return doubleDown(bound.divide(m.d(), new MathContext(40, RoundingMode.FLOOR)));
  }

  /**
   * Tells whether the first call of the relaxation, at the root, failed by a Farkas proof over its
   * rows alone, with no bound on the variables. Such a proof does not rest on the end of JaCoP's
   * float range that caps a var float declared without bounds, so the rows, and the model, have no
   * solution at all.
   *
   * @return true if the root failure is proved by the rows alone.
   */
  public boolean rootInfeasibleWithoutRange() {
    return rootInfeasibleWithoutRange;
  }

  private boolean rootInfeasibleWithoutRange;

  // the Farkas test of infeasible over the rows alone, every box taken as infinite: the domains at
  // the root may already be narrowed from the end of the float range (g = 1e140 f with g capped at
  // 1e150 bounds f by 1e10), and the envelope rows of products are built from the box
  private boolean infeasibleWithoutRange(double[] y) {
    if (products.length > 0) {
      return false;
    }
    double[] lo = boxLo.clone();
    double[] hi = boxHi.clone();
    try {
      Arrays.fill(boxLo, Double.NEGATIVE_INFINITY);
      Arrays.fill(boxHi, Double.POSITIVE_INFINITY);
      if (paddedInfeasible(y, new double[columns.length], new double[columns.length])) {
        return true;
      }
      for (Scaled m : multipliers(y)) {
        if (exactInfeasible(m)) {
          return true;
        }
      }
      return false;
    } finally {
      System.arraycopy(lo, 0, boxLo, 0, lo.length);
      System.arraycopy(hi, 0, boxHi, 0, hi.length);
    }
  }

  // the Farkas test of paddedInfeasible in exact arithmetic
  private boolean exactInfeasible(Scaled m) {
    int n = columns.length;
    BigDecimal[] gLo = new BigDecimal[n];
    BigDecimal[] gHi = new BigDecimal[n];
    Arrays.fill(gLo, BigDecimal.ZERO);
    Arrays.fill(gHi, BigDecimal.ZERO);
    // the sides y s, null for an infinite end
    BigDecimal sLo = BigDecimal.ZERO;
    BigDecimal sHi = BigDecimal.ZERO;
    for (int i = 0; i < m.ys().length; i++) {
      BigDecimal yi = m.ys()[i];
      if (yi.signum() == 0) {
        continue;
      }
      double a = yi.signum() > 0 ? rowLo[i] : rowHi[i];
      double b = yi.signum() > 0 ? rowHi[i] : rowLo[i];
      sLo = sLo == null || Double.isInfinite(a) ? null : sLo.add(yi.multiply(exact(a)));
      sHi = sHi == null || Double.isInfinite(b) ? null : sHi.add(yi.multiply(exact(b)));
      for (int k = 0; k < rowColumns[i].length; k++) {
        int j = rowColumns[i][k];
        BigDecimal t1 = yi.multiply(exact(weightLo(i, k)));
        BigDecimal t2 = yi.multiply(exact(weightHi(i, k)));
        gLo[j] = gLo[j].add(t1.min(t2));
        gHi[j] = gHi[j].add(t1.max(t2));
      }
    }
    BigDecimal xLo = BigDecimal.ZERO;
    BigDecimal xHi = BigDecimal.ZERO;
    for (int j = 0; j < n; j++) {
      BigDecimal low = exactMin(gLo[j], gHi[j], boxLo[j], boxHi[j]);
      BigDecimal high = exactMin(gHi[j].negate(), gLo[j].negate(), boxLo[j], boxHi[j]);
      xLo = xLo == null || low == null ? null : xLo.add(low);
      xHi = xHi == null || high == null ? null : xHi.subtract(high);
    }
    return xHi != null && sLo != null && xHi.compareTo(sLo) < 0
        || xLo != null && sHi != null && xLo.compareTo(sHi) > 0;
  }

  // the lowest product of two intervals, rounded down; 0 times an infinite bound is 0
  private static double intervalProductMin(double aLo, double aHi, double bLo, double bHi) {
    if (aLo == 0 && aHi == 0) {
      return 0;
    }
    return Math.min(
        Math.min(mulDown(aLo, bLo), mulDown(aLo, bHi)),
        Math.min(mulDown(aHi, bLo), mulDown(aHi, bHi)));
  }

  private static double mulDown(double a, double b) {
    if (a == 0 || b == 0) {
      return 0;
    }
    double p = a * b;
    return Double.isInfinite(p) ? p : Math.nextDown(p);
  }

  private static double mulUp(double a, double b) {
    if (a == 0 || b == 0) {
      return 0;
    }
    double p = a * b;
    return Double.isInfinite(p) ? p : Math.nextUp(p);
  }

  /**
   * Returns the value of a variable at the optimum of the last solve of the relaxation, or NaN when
   * the variable is not in the relaxation or the last solve was not at this store level or above.
   *
   * @param v the variable
   * @param level the store level of the search node
   * @return the value, or NaN
   */
  public double pointValue(FloatVar v, int level) {
    Integer j = columnOf.get(v);
    if (j == null || pointStamp < 0 || pointStamp > level) {
      return Double.NaN;
    }
    return point[j];
  }

  /**
   * Returns the number of rows.
   *
   * @return the rows
   */
  public int rows() {
    return rowColumns.length;
  }

  /**
   * Returns the work of the simplex so far ({@link RevisedDualSimplex#work()}, updates of a dense
   * tableau entry), a measure of its time that does not depend on the load of the machine.
   *
   * @return the work
   */
  public long work() {
    return replacedWork + (lp == null ? 0 : lp.work());
  }

  /**
   * Returns the solves, the bounds it raised and the boxes it failed, for statistics.
   *
   * @return {solves, bounds, failures}
   */
  public long[] counts() {
    return new long[] {solves, bounds, failures};
  }

  @Override
  public String toString() {
    return id()
        + " : LinearFloatRelaxation("
        + rowColumns.length
        + " rows, "
        + columns.length
        + " columns, cost "
        + cost
        + ")";
  }
}
