/*
 * KnapsackRowBounds.java
 * <p>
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

package org.jacop.constraints.knapsack;

import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * A redundant constraint that bounds the capacity and the profit of a knapsack, the sums of the
 * weights and of the profits of its items, by the linear relaxation of the knapsack together with
 * linear rows over both sums. The points (capacity, profit) of the relaxation form a convex polygon
 * whose upper side takes the items from the most to the least efficient and whose lower side the
 * other way round; the rows cut it with half-planes. This constraint narrows the capacity and the
 * profit to the bounds of the cut polygon at once.
 *
 * <p>{@link Knapsack} reaches the bounds of the relaxation alone and a linear constraint those of
 * its row alone, but together they narrow each other in turns: with a row such as profit - capacity
 * &gt;= c and items of nearly the same efficiency, the upper side of the polygon is nearly parallel
 * to the row, and each turn moves the maximal capacity and profit by one or two units, hundreds of
 * millions of times, before the bounds meet or the items are pruned.
 *
 * <p>The capacity is narrowed to the integer points at which some profit lies between the lower and
 * the upper side and the rows, and the profit the same way with the roles swapped, when that moves
 * a bound far. The sides are evaluated exactly in long arithmetic. Every side is concave or convex
 * in the capacity, so the points form an interval, and an infeasible point tells from the slopes of
 * a violated pair of sides on which side of it the interval lies; a binary search finds it.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class KnapsackRowBounds extends Constraint implements Copyable<KnapsackRowBounds> {

  /**
   * A row {@code capacityCoefficient * capacity + profitCoefficient * profit + sum(coefficients *
   * others) <= rhs}, or {@code = rhs} when it is an equality.
   *
   * @param capacityCoefficient the coefficient of the capacity, not zero.
   * @param profitCoefficient the coefficient of the profit, not zero.
   * @param others the other variables of the row.
   * @param coefficients the coefficients of the other variables.
   * @param equality true for an equality, false for at most.
   * @param rhs the right hand side.
   */
  public record Row(
      int capacityCoefficient,
      int profitCoefficient,
      IntVar[] others,
      int[] coefficients,
      boolean equality,
      long rhs) {

    /**
     * It checks the row.
     *
     * @throws IllegalArgumentException if a coefficient of the capacity or the profit is zero, or
     *     the other variables and their coefficients differ in length.
     */
    public Row {
      if (capacityCoefficient == 0 || profitCoefficient == 0) {
        throw new IllegalArgumentException(
            "KnapsackRowBounds needs a row with both the capacity and the profit");
      }
      if (others.length != coefficients.length) {
        throw new IllegalArgumentException(
            "KnapsackRowBounds has a row with variables and coefficients of different length");
      }
    }

    @Override
    public boolean equals(Object other) {
      return other instanceof Row row
          && capacityCoefficient == row.capacityCoefficient
          && profitCoefficient == row.profitCoefficient
          && equality == row.equality
          && rhs == row.rhs
          && Arrays.equals(others, row.others)
          && Arrays.equals(coefficients, row.coefficients);
    }

    @Override
    public int hashCode() {
      int result = 31 * capacityCoefficient + profitCoefficient;
      result = 31 * result + Arrays.hashCode(others);
      result = 31 * result + Arrays.hashCode(coefficients);
      result = 31 * result + Boolean.hashCode(equality);
      return 31 * result + Long.hashCode(rhs);
    }

    @Override
    public String toString() {
      return "Row[capacityCoefficient="
          + capacityCoefficient
          + ", profitCoefficient="
          + profitCoefficient
          + ", others="
          + Arrays.toString(others)
          + ", coefficients="
          + Arrays.toString(coefficients)
          + ", equality="
          + equality
          + ", rhs="
          + rhs
          + "]";
    }
  }

  private static final AtomicInteger idNumber = new AtomicInteger(0);

  // the capacity and the profit are narrowed in turns at most this many times per call
  private static final int MAX_PASSES = 4;

  /*
   * A bound is moved only by at least MIN_JUMP units and a 2^JUMP_SHIFT-th of its domain. Where the
   * polygon is thinner than a unit, the integer points are rare: a side against a row whose other
   * variable follows the bounds (capacity + profit = obj) then lowered the maximal capacity by one,
   * Knapsack the maximal profit by one, and so on, as the rules of the relaxation alone did on the
   * minimal side. The jumps this constraint is for are long; the last units are left to Knapsack
   * and the rows.
   */
  private static final long MIN_JUMP = 64;
  private static final int JUMP_SHIFT = 20;

  private final IntVar[] quantity;
  private final int[] weights;
  private final int[] profits;
  private final IntVar capacity;
  private final IntVar profit;
  private final Row[] rows;

  // per axis (0 the capacity, 1 the profit), the items from the most to the least of the other
  // coordinate per unit of the axis
  private final int[][] order = new int[2][];

  // the pieces of the upper and the lower side of the polygon along the current axis
  private final Side upper;
  private final Side lower;

  // the coordinates of the items along the current axis and across it
  private int[] along;
  private int[] across;

  // the sums of the minimal quantities along and across the axis, and the bounds across it
  private long alongBase;
  private long acrossBase;
  private long acrossMin;
  private long acrossMax;

  // the linear sides of the rows: (n0 + n1 * x) / d across, at most or at least
  private final long[] lineN0;
  private final long[] lineN1;
  private final long[] lineD;
  private final boolean[] lineUpper;
  private int lines;

  // the sources of the least upper and the greatest lower side of the last feasibility check
  private int upperSource;
  private int lowerSource;

  private static final int SIDE = -1;
  private static final int BOUND = -2;

  /**
   * It constructs the constraint.
   *
   * @param profits the profits of the items, positive.
   * @param weights the weights of the items, positive.
   * @param quantity the quantities of the items.
   * @param capacity the sum of the weights times the quantities.
   * @param profit the sum of the profits times the quantities.
   * @param rows the rows over the capacity and the profit.
   * @throws IllegalArgumentException if the lengths differ, a weight or a profit is not positive, a
   *     quantity listed twice has weights or profits that add up beyond an int, or the {@link
   *     Knapsack#magnitude} of the items is beyond {@link Knapsack#MAGNITUDE_LIMIT}.
   */
  public KnapsackRowBounds(
      int[] profits, int[] weights, IntVar[] quantity, IntVar capacity, IntVar profit, Row[] rows) {
    checkInputForNullness(
        new String[] {"profits", "weights", "quantity", "capacity", "profit", "rows"},
        new Object[] {profits},
        new Object[] {weights},
        quantity,
        new Object[] {capacity},
        new Object[] {profit},
        rows);
    if (profits.length != weights.length || profits.length != quantity.length) {
      throw new IllegalArgumentException(
          "KnapsackRowBounds has profits, weights and quantities of different length");
    }
    Map<IntVar, Integer> position = new IdentityHashMap<>();
    int[] w = new int[quantity.length];
    int[] p = new int[quantity.length];
    IntVar[] q = new IntVar[quantity.length];
    int n = 0;
    for (int i = 0; i < quantity.length; i++) {
      if (weights[i] <= 0 || profits[i] <= 0) {
        throw new IllegalArgumentException("KnapsackRowBounds needs positive weights and profits");
      }
      Integer k = position.putIfAbsent(quantity[i], n);
      if (k == null) {
        q[n] = quantity[i];
        w[n] = weights[i];
        p[n++] = profits[i];
      } else {
        w[k] = merged(w[k], weights[i]);
        p[k] = merged(p[k], profits[i]);
      }
    }
    this.quantity = Arrays.copyOf(q, n);
    this.weights = Arrays.copyOf(w, n);
    this.profits = Arrays.copyOf(p, n);
    this.capacity = capacity;
    this.profit = profit;
    this.rows = rows.clone();
    if (Knapsack.magnitude(this.weights, this.profits, this.quantity) > Knapsack.MAGNITUDE_LIMIT) {
      throw new IllegalArgumentException(
          "KnapsackRowBounds does not accept weights or profits times quantities beyond "
              + Knapsack.MAGNITUDE_LIMIT);
    }
    order[0] = byRatio(this.profits, this.weights);
    order[1] = byRatio(this.weights, this.profits);
    upper = new Side(n);
    lower = new Side(n);
    lineN0 = new long[2 * rows.length];
    lineN1 = new long[2 * rows.length];
    lineD = new long[2 * rows.length];
    lineUpper = new boolean[2 * rows.length];
    numberId = idNumber.incrementAndGet();
    // with Knapsack, after the linear constraints of few variables
    queueIndex = 1;
    setScope(
        Stream.of(
                Arrays.stream(this.quantity),
                Stream.of(capacity, profit),
                Arrays.stream(rows).flatMap(r -> Arrays.stream(r.others())))
            .flatMap(s -> s)
            .map(Var.class::cast)
            .distinct());
  }

  private static int merged(int a, int b) {
    try {
      return Math.addExact(a, b);
    } catch (ArithmeticException _) {
      throw new IllegalArgumentException(
          "KnapsackRowBounds: the weights or profits of a quantity listed twice exceed an int");
    }
  }

  // the items by top[i] / bottom[i], largest first
  private static int[] byRatio(int[] top, int[] bottom) {
    return IntStream.range(0, top.length)
        .boxed()
        .sorted((i, j) -> Long.compare((long) top[j] * bottom[i], (long) top[i] * bottom[j]))
        .mapToInt(Integer::intValue)
        .toArray();
  }

  /** The pieces of one side of the polygon, relative to the minimal quantities. */
  private static final class Side {
    final int[] item;
    final long[] start;
    final long[] sum;
    int size;

    Side(int n) {
      item = new int[n];
      start = new long[n];
      sum = new long[n];
    }

    // the last piece that starts at or before u, or -1 without pieces
    int pieceAt(long u) {
      int low = 0;
      int high = size - 1;
      while (low < high) {
        int mid = (low + high + 1) >>> 1;
        if (start[mid] <= u) {
          low = mid;
        } else {
          high = mid - 1;
        }
      }
      return size == 0 ? -1 : low;
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  public void consistency(Store store) {
    for (int pass = 0; pass < MAX_PASSES; pass++) {
      boolean narrowed = narrow(store, 0);
      narrowed |= narrow(store, 1);
      if (!narrowed) {
        return;
      }
    }
  }

  // narrows the variable of the axis to the bounds of the cut polygon; true when it changed
  private boolean narrow(Store store, int axis) {
    IntVar x = axis == 0 ? capacity : profit;
    IntVar y = axis == 0 ? profit : capacity;
    along = axis == 0 ? weights : profits;
    across = axis == 0 ? profits : weights;
    long alongTotal = prepare(order[axis]);
    acrossMin = y.min();
    acrossMax = y.max();
    long low = Math.max(x.min(), alongBase);
    long high = Math.min(x.max(), alongBase + alongTotal);
    if (low > high) {
      throw Store.failException;
    }
    prepareLines(axis, low, high);
    if (!feasible(low) || !feasible(high)) {
      long[] interval = feasibleInterval(low, high);
      low = interval[0];
      high = interval[1];
    }
    // only jumps: a bound moved by a few units is left to Knapsack and the rows
    long jump = Math.max(MIN_JUMP, ((long) x.max() - x.min()) >> JUMP_SHIFT);
    low = low - x.min() >= jump ? low : x.min();
    high = x.max() - high >= jump ? high : x.max();
    if (low == x.min() && high == x.max()) {
      return false;
    }
    x.domain.in(store.level, x, (int) low, (int) high);
    return true;
  }

  // the sides of the polygon along the axis; returns the length of the axis covered
  private long prepare(int[] itemOrder) {
    alongBase = 0;
    acrossBase = 0;
    for (int i = 0; i < quantity.length; i++) {
      alongBase += (long) quantity[i].min() * along[i];
      acrossBase += (long) quantity[i].min() * across[i];
    }
    long total = fill(upper, itemOrder, false);
    fill(lower, itemOrder, true);
    return total;
  }

  private long fill(Side side, int[] itemOrder, boolean reversed) {
    long start = 0;
    long sum = 0;
    side.size = 0;
    for (int k = 0; k < itemOrder.length; k++) {
      int i = itemOrder[reversed ? itemOrder.length - 1 - k : k];
      long range = (long) quantity[i].max() - quantity[i].min();
      if (range > 0) {
        side.item[side.size] = i;
        side.start[side.size] = start;
        side.sum[side.size++] = sum;
        start += range * along[i];
        sum += range * across[i];
      }
    }
    return start;
  }

  // the linear sides of the rows that stay within a long over the axis from low to high
  private void prepareLines(int axis, long low, long high) {
    lines = 0;
    for (Row row : rows) {
      int coefficientAlong = axis == 0 ? row.capacityCoefficient() : row.profitCoefficient();
      int coefficientAcross = axis == 0 ? row.profitCoefficient() : row.capacityCoefficient();
      long[] others = othersRange(row);
      if (others[0] != Long.MIN_VALUE) {
        // along * x + across * y <= rhs - min(others)
        addLine(coefficientAlong, coefficientAcross, row.rhs() - others[0], true, low, high);
      }
      if (row.equality() && others[1] != Long.MIN_VALUE) {
        // along * x + across * y >= rhs - max(others)
        addLine(coefficientAlong, coefficientAcross, row.rhs() - others[1], false, low, high);
      }
    }
  }

  // the minimum and the maximum of the other terms of the row, Long.MIN_VALUE when beyond a long
  private static long[] othersRange(Row row) {
    long min = 0;
    long max = 0;
    boolean minFits = true;
    boolean maxFits = true;
    for (int k = 0; k < row.others().length; k++) {
      long a = (long) row.coefficients()[k] * row.others()[k].min();
      long b = (long) row.coefficients()[k] * row.others()[k].max();
      try {
        min = minFits ? Math.addExact(min, Math.min(a, b)) : 0;
      } catch (ArithmeticException _) {
        minFits = false;
      }
      try {
        max = maxFits ? Math.addExact(max, Math.max(a, b)) : 0;
      } catch (ArithmeticException _) {
        maxFits = false;
      }
    }
    boolean rhsFits = Math.abs(row.rhs()) < 1L << 62 && Math.abs(min) < 1L << 62;
    boolean maxRhsFits = Math.abs(row.rhs()) < 1L << 62 && Math.abs(max) < 1L << 62;
    return new long[] {
      minFits && rhsFits ? min : Long.MIN_VALUE, maxFits && maxRhsFits ? max : Long.MIN_VALUE
    };
  }

  /*
   * along * x + across * y <= bound (atMost) or >= bound, as a side across: y <= or >= (n0 + n1 *
   * x) / d with d > 0. A side whose numerator leaves a long somewhere over the axis is left out,
   * which only weakens the pruning, and the same sides hold at every point of one search.
   */
  private void addLine(
      int coefficientAlong,
      int coefficientAcross,
      long bound,
      boolean atMost,
      long low,
      long high) {
    // the sums are integers, so the row divided by the gcd of its two coefficients rounds its bound
    // inwards: 3 * x - 3 * y <= 10 is x - y <= 3, which the polygon of reals would read as 3.33
    long g = gcd(Math.abs((long) coefficientAlong), Math.abs((long) coefficientAcross));
    long reduced = atMost ? Math.floorDiv(bound, g) : -Math.floorDiv(-bound, g);
    long sign = coefficientAcross > 0 ? 1 : -1;
    long n0 = sign * reduced;
    long n1 = -sign * (coefficientAlong / g);
    try {
      Math.addExact(n0, Math.multiplyExact(n1, low));
      Math.addExact(n0, Math.multiplyExact(n1, high));
    } catch (ArithmeticException _) {
      return;
    }
    lineN0[lines] = n0;
    lineN1[lines] = n1;
    lineD[lines] = Math.abs((long) coefficientAcross) / g;
    // dividing by a negative coefficient turns at most into at least
    lineUpper[lines++] = atMost == coefficientAcross > 0;
  }

  private static long gcd(long p, long q) {
    while (q != 0) {
      long t = p % q;
      p = q;
      q = t;
    }
    return p;
  }

  /*
   * Whether some y at x lies within the sides of the polygon and the rows, and within its bounds and
   * the rows; on a violation it records the pair of sources. The sides are not compared with the
   * bounds of y: Knapsack applies those rules itself, and a side against a bound of y would add the
   * capacity at most the largest weight of the maximal profit, whose rounding together with the
   * profit of the maximal capacity lowers both by one per round when one item is left.
   */
  private boolean feasible(long x) {
    long u = x - alongBase;
    int upperLine = tightestLine(x, true);
    int lowerLine = tightestLine(x, false);
    long[] rowUpper = upperLine < 0 ? null : lineValue(upperLine, x);
    long[] rowLower = lowerLine < 0 ? null : lineValue(lowerLine, x);
    if (rowLower != null && compare(sideValue(upper, u), rowLower) < 0) {
      return violated(SIDE, lowerLine);
    }
    if (rowUpper != null && compare(rowUpper, sideValue(lower, u)) < 0) {
      return violated(upperLine, SIDE);
    }
    long[] least = {acrossMax, 0, 1};
    int upperBinding = BOUND;
    if (rowUpper != null && compare(rowUpper, least) < 0) {
      least = rowUpper;
      upperBinding = upperLine;
    }
    long[] greatest = {acrossMin, 0, 1};
    int lowerBinding = BOUND;
    if (rowLower != null && compare(rowLower, greatest) > 0) {
      greatest = rowLower;
      lowerBinding = lowerLine;
    }
    return compare(least, greatest) >= 0 || violated(upperBinding, lowerBinding);
  }

  // the first line of the kind that is the tightest at x, -1 when there is none
  private int tightestLine(long x, boolean upperKind) {
    int tightest = -1;
    long[] tightestValue = null;
    for (int k = 0; k < lines; k++) {
      if (lineUpper[k] == upperKind) {
        long[] value = lineValue(k, x);
        if (tightest < 0
            || (upperKind
                ? compare(value, tightestValue) < 0
                : compare(value, tightestValue) > 0)) {
          tightest = k;
          tightestValue = value;
        }
      }
    }
    return tightest;
  }

  // the value of a line at x as its floor, the remainder and the denominator
  private long[] lineValue(int k, long x) {
    long numerator = lineN0[k] + lineN1[k] * x;
    return new long[] {
      Math.floorDiv(numerator, lineD[k]), Math.floorMod(numerator, lineD[k]), lineD[k]
    };
  }

  private boolean violated(int upperBinding, int lowerBinding) {
    upperSource = upperBinding;
    lowerSource = lowerBinding;
    return false;
  }

  // the side at u relative to the minimal quantities, as {floor, remainder, denominator}
  private long[] sideValue(Side side, long u) {
    int k = side.pieceAt(u);
    if (k < 0) {
      return new long[] {acrossBase, 0, 1};
    }
    int i = side.item[k];
    long rel = u - side.start[k];
    long product = across[i] * (rel % along[i]);
    long whole = acrossBase + side.sum[k] + across[i] * (rel / along[i]) + product / along[i];
    return new long[] {whole, product % along[i], along[i]};
  }

  private static int compare(long[] a, long[] b) {
    return compare(a[0], a[1], a[2], b);
  }

  // compares floor + remainder / denominator, the remainders below their denominators
  private static int compare(long floor, long remainder, long denominator, long[] b) {
    if (floor != b[0]) {
      return Long.compare(floor, b[0]);
    }
    return Long.compare(remainder * b[2], b[1] * denominator);
  }

  // the integer points of [low, high] with some y between the sides, or a failure
  private long[] feasibleInterval(long low, long high) {
    long left = low;
    long right = high;
    long point = Long.MIN_VALUE;
    while (left <= right && point == Long.MIN_VALUE) {
      long mid = left + (right - left) / 2;
      if (feasible(mid)) {
        point = mid;
      } else {
        int direction = direction(mid);
        if (direction == 0) {
          throw Store.failException;
        }
        if (direction > 0) {
          left = mid + 1;
        } else {
          right = mid - 1;
        }
      }
    }
    if (point == Long.MIN_VALUE) {
      throw Store.failException;
    }
    return new long[] {lastFeasible(point, left, -1), lastFeasible(point, right, 1)};
  }

  // the feasible point farthest from the feasible point towards the limit, in the step's direction
  private long lastFeasible(long point, long limit, int step) {
    long good = point;
    long bad = limit + step;
    while (Math.abs(bad - good) > 1) {
      long mid = good + (bad - good) / 2;
      if (feasible(mid)) {
        good = mid;
      } else {
        bad = mid;
      }
    }
    return good;
  }

  /*
   * At an infeasible point the least upper side is below the greatest lower side; their difference
   * is concave, so it is nonnegative only on one side of the point: to the right when it grows to
   * the right, to the left when it grows to the left, and nowhere when the point is its maximum.
   */
  private int direction(long x) {
    long u = x - alongBase;
    if (slopeAbove(u, true) > 0) {
      return 1;
    }
    return slopeAbove(u, false) < 0 ? -1 : 0;
  }

  // compares the slope of the binding upper side with that of the binding lower side
  private int slopeAbove(long u, boolean right) {
    long[] up = slope(upperSource, upper, u, right);
    long[] down = slope(lowerSource, lower, u, right);
    return Long.compare(up[0] * down[1], down[0] * up[1]);
  }

  // the slope of a source to the right or the left of u, as {numerator, positive denominator}
  private long[] slope(int source, Side side, long u, boolean right) {
    if (source == BOUND) {
      return new long[] {0, 1};
    }
    if (source >= 0) {
      return new long[] {lineN1[source], lineD[source]};
    }
    int k = side.pieceAt(u);
    if (k < 0) {
      return new long[] {0, 1};
    }
    if (!right && k > 0 && side.start[k] == u) {
      k--;
    }
    int i = side.item[k];
    return new long[] {across[i], along[i]};
  }

  @Override
  public String toString() {
    StringBuilder result = new StringBuilder(id());
    result.append(" : KnapsackRowBounds([");
    for (int i = 0; i < quantity.length; i++) {
      result.append(i == 0 ? "" : ", ").append(weights[i]).append('/').append(profits[i]);
      result.append(" * ").append(quantity[i]);
    }
    result.append("], ").append(capacity).append(", ").append(profit);
    for (Row row : rows) {
      result.append(", ").append(row.capacityCoefficient()).append(" * capacity + ");
      result.append(row.profitCoefficient()).append(" * profit");
      for (int k = 0; k < row.others().length; k++) {
        result.append(" + ").append(row.coefficients()[k]).append(" * ").append(row.others()[k]);
      }
      result.append(row.equality() ? " = " : " <= ").append(row.rhs());
    }
    return result.append(')').toString();
  }

  @Override
  public KnapsackRowBounds copy(VarMap map) {
    Row[] copied = new Row[rows.length];
    for (int r = 0; r < rows.length; r++) {
      Row row = rows[r];
      IntVar[] others = new IntVar[row.others().length];
      for (int k = 0; k < others.length; k++) {
        others[k] = map.get(row.others()[k]);
      }
      copied[r] =
          new Row(
              row.capacityCoefficient(),
              row.profitCoefficient(),
              others,
              row.coefficients(),
              row.equality(),
              row.rhs());
    }
    IntVar[] q = new IntVar[quantity.length];
    for (int i = 0; i < q.length; i++) {
      q[i] = map.get(quantity[i]);
    }
    return new KnapsackRowBounds(profits, weights, q, map.get(capacity), map.get(profit), copied);
  }
}
