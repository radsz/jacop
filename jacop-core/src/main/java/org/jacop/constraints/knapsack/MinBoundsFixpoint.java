/*
 * MinBoundsFixpoint.java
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

import java.math.BigInteger;

/**
 * The least fixpoint of the two rules of the knapsack relaxation that raise the minimal capacity
 * and the minimal profit. The minimal capacity w is at least the weight A(p) that the most
 * efficient items need to bring the minimal profit p, and the minimal profit is at least the profit
 * that the least efficient items bring with the weight w. Both are integers, so the rules round up,
 * and when the items that the two rules use have nearly the same efficiency each rounding gains one
 * unit more than the relaxation loses: applied in turn, the rules raise both minimums by one per
 * pass, up to hundreds of millions of passes.
 *
 * <p>The rules hold at the point (w, p) when some integer weight lies between A(p) and the largest
 * weight B(p) whose least profit is at most p. A is convex and B concave, both piecewise linear
 * with one piece per item, so this class walks the pieces from the minimal profit and finds the
 * least such p exactly: where B - A is at least 1 an integer always lies between them, where it is
 * in [0, 1) at most one does, and the count of those is a difference of two floor sums, so a binary
 * search finds the first one. All the arithmetic of the pieces is exact.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class MinBoundsFixpoint {

  private final long[] weightOfOne;
  private final long[] profitOfOne;
  private final long[] weightSum;
  private final long[] profitSum;
  private final int size;
  private long totalWeight;
  private long totalProfit;

  private MinBoundsFixpoint(TreeLeaf[] leaves) {
    int n = leaves.length;
    weightOfOne = new long[n];
    profitOfOne = new long[n];
    weightSum = new long[n];
    profitSum = new long[n];
    int k = 0;
    for (TreeLeaf leaf : leaves) {
      if (leaf.max() > 0) {
        weightOfOne[k] = leaf.weightOfOne;
        profitOfOne[k] = leaf.profitOfOne;
        weightSum[k] = leaf.getWSum();
        profitSum[k] = leaf.getPSum();
        totalWeight += weightSum[k];
        totalProfit += profitSum[k];
        k++;
      }
    }
    size = k;
  }

  /**
   * Computes the least fixpoint of the two rules above the given minimums, relative to the slices.
   *
   * @param leaves the leaves from the most to the least efficient
   * @param minWeight the minimal capacity above the already used capacity, positive
   * @param minProfit the minimal profit above the already obtained profit, positive
   * @param maxWeight the maximal capacity above the already used capacity
   * @param maxProfit the maximal profit above the already obtained profit
   * @return the raised minimal capacity and minimal profit, or null when the least fixpoint is
   *     above the maximal capacity or the maximal profit, or the items can not reach it
   */
  static long[] compute(
      TreeLeaf[] leaves, long minWeight, long minProfit, long maxWeight, long maxProfit) {
    MinBoundsFixpoint fixpoint = new MinBoundsFixpoint(leaves);
    long weightLimit = Math.min(maxWeight, fixpoint.totalWeight);
    long profitLimit = Math.min(maxProfit, fixpoint.totalProfit);
    if (fixpoint.size == 0 || minWeight > weightLimit || minProfit > profitLimit) {
      return null;
    }
    long start = Math.max(minProfit, fixpoint.leastProfit(minWeight));
    if (start > profitLimit) {
      return null;
    }
    if (fixpoint.leastWeight(start) <= minWeight) {
      return new long[] {minWeight, start};
    }
    long profit = fixpoint.firstIntegerBetween(start, profitLimit);
    if (profit < 0) {
      return null;
    }
    long weight = fixpoint.leastWeight(profit);
    return weight <= weightLimit ? new long[] {weight, profit} : null;
  }

  /** The least profit of the given weight, rounded up: the least efficient items first. */
  private long leastProfit(long weight) {
    long used = 0;
    long obtained = 0;
    int j = size - 1;
    while (j > 0 && used + weightSum[j] < weight) {
      used += weightSum[j];
      obtained += profitSum[j];
      j--;
    }
    return obtained + ceilScaled(weight - used, profitOfOne[j], weightOfOne[j]);
  }

  /** The least weight of the given profit, rounded up: the most efficient items first. */
  private long leastWeight(long profit) {
    long used = 0;
    long obtained = 0;
    int i = 0;
    while (i < size - 1 && obtained + profitSum[i] < profit) {
      used += weightSum[i];
      obtained += profitSum[i];
      i++;
    }
    return used + ceilScaled(profit - obtained, weightOfOne[i], profitOfOne[i]);
  }

  /** It computes ceil(amount * numerator / denominator) for amount up to 2^61 without overflow. */
  private static long ceilScaled(long amount, long numerator, long denominator) {
    long whole = Math.floorDiv(amount, denominator);
    long rest = Math.floorMod(amount, denominator);
    return whole * numerator + Math.ceilDiv(rest * numerator, denominator);
  }

  /**
   * The least profit p in [from, to] with an integer between A(p) and B(p), or -1 if there is none.
   */
  private long firstIntegerBetween(long from, long to) {
    // piece i of A: profits [left, left + profitSum[i]] after used weight leftWeight;
    // piece j of B: profits [right, right + profitSum[j]] after used weight rightWeight
    int i = 0;
    long left = 0;
    long leftWeight = 0;
    int j = size - 1;
    long right = 0;
    long rightWeight = 0;
    long start = from;
    while (start <= to) {
      while (left + profitSum[i] < start) {
        left += profitSum[i];
        leftWeight += weightSum[i];
        i++;
      }
      while (right + profitSum[j] < start) {
        right += profitSum[j];
        rightWeight += weightSum[j];
        j--;
      }
      long end = Math.min(left + profitSum[i], right + profitSum[j]);
      Piece piece =
          new Piece(
              Line.of(weightOfOne[i], profitOfOne[i], leftWeight, left),
              Line.of(weightOfOne[j], profitOfOne[j], rightWeight, right));
      long found = piece.first(start, Math.min(end, to));
      if (found >= 0) {
        return found;
      }
      start = end + 1;
    }
    return -1;
  }

  /** The line w = (slope * p + offset) / denominator of a piece of A or B. */
  private record Line(BigInteger slope, BigInteger offset, BigInteger denominator) {

    // w = weightBefore + (p - profitBefore) * weight / profit
    static Line of(long weight, long profit, long weightBefore, long profitBefore) {
      BigInteger w = BigInteger.valueOf(weight);
      BigInteger p = BigInteger.valueOf(profit);
      BigInteger offset =
          BigInteger.valueOf(weightBefore)
              .multiply(p)
              .subtract(BigInteger.valueOf(profitBefore).multiply(w));
      return new Line(w, offset, p);
    }
  }

  /** A piece where both A and B are linear. */
  private record Piece(Line lower, Line upper) {

    /**
     * The first p in [start, end] with an integer between A(p) and B(p), or -1. The difference B(p)
     * - A(p) is (k * p + c) / d.
     */
    long first(long start, long end) {
      BigInteger d = lower.denominator.multiply(upper.denominator);
      BigInteger k =
          upper.slope.multiply(lower.denominator).subtract(lower.slope.multiply(upper.denominator));
      BigInteger c =
          upper
              .offset
              .multiply(lower.denominator)
              .subtract(lower.offset.multiply(upper.denominator));
      int sign = k.signum();
      if (sign == 0) {
        return constantDifference(c, d, start, end);
      }
      if (sign > 0) {
        return increasingDifference(k, c, d, start, end);
      }
      return decreasingDifference(k.negate(), c, d, start, end);
    }

    private long constantDifference(BigInteger c, BigInteger d, long start, long end) {
      if (c.compareTo(d) >= 0) {
        return start;
      }
      return c.signum() >= 0 ? search(start, end) : -1;
    }

    // the difference reaches 0 at ceil(-c / k) and 1 at ceil((d - c) / k)
    private long increasingDifference(
        BigInteger k, BigInteger c, BigInteger d, long start, long end) {
      long one = clamp(ceilDiv(d.subtract(c), k));
      long zero = clamp(ceilDiv(c.negate(), k));
      long found = search(Math.max(start, zero), Math.min(end, one - 1));
      if (found >= 0) {
        return found;
      }
      return one <= end ? Math.max(start, one) : -1;
    }

    // the difference is at least 1 up to floor((c - d) / k) and at least 0 up to floor(c / k)
    private long decreasingDifference(
        BigInteger k, BigInteger c, BigInteger d, long start, long end) {
      if (BigInteger.valueOf(start).compareTo(floorDiv(c.subtract(d), k)) <= 0) {
        return start;
      }
      return search(start, Math.min(end, clamp(floorDiv(c, k))));
    }

    /**
     * The first p in [from, to] with an integer between A(p) and B(p), where B(p) - A(p) is in [0,
     * 1) so that their number, floor(B(p)) - ceil(A(p)) + 1, is 0 or 1.
     */
    private long search(long from, long to) {
      if (from > to || count(from, to).signum() == 0) {
        return -1;
      }
      long low = from;
      long high = to;
      while (low < high) {
        long middle = low + (high - low) / 2;
        if (count(from, middle).signum() > 0) {
          high = middle;
        } else {
          low = middle + 1;
        }
      }
      return low;
    }

    // the sum over p in [from, to] of floor(B(p)) - ceil(A(p)) + 1
    private BigInteger count(long from, long to) {
      BigInteger n = BigInteger.valueOf(to - from + 1);
      BigInteger p = BigInteger.valueOf(from);
      BigInteger floors =
          floorSum(n, upper.denominator, upper.slope, upper.slope.multiply(p).add(upper.offset));
      BigInteger negatedCeilings =
          floorSum(
              n,
              lower.denominator,
              lower.slope.negate(),
              lower.slope.multiply(p).add(lower.offset).negate());
      return floors.add(negatedCeilings).add(n);
    }
  }

  /** The sum of floor((a * i + b) / m) over i in [0, n), m positive, a and b of any sign. */
  static BigInteger floorSum(BigInteger n, BigInteger m, BigInteger a, BigInteger b) {
    BigInteger result = BigInteger.ZERO;
    BigInteger pairs = n.multiply(n.subtract(BigInteger.ONE)).shiftRight(1);
    BigInteger[] qa = floorDivMod(a, m);
    BigInteger[] qb = floorDivMod(b, m);
    result = result.add(pairs.multiply(qa[0])).add(n.multiply(qb[0]));
    BigInteger an = qa[1];
    BigInteger bn = qb[1];
    BigInteger mn = m;
    BigInteger count = n;
    // the Euclidean-like reduction for 0 <= a, b < m
    while (true) {
      if (an.compareTo(mn) >= 0) {
        BigInteger[] q = an.divideAndRemainder(mn);
        result =
            result.add(count.multiply(count.subtract(BigInteger.ONE)).shiftRight(1).multiply(q[0]));
        an = q[1];
      }
      if (bn.compareTo(mn) >= 0) {
        BigInteger[] q = bn.divideAndRemainder(mn);
        result = result.add(count.multiply(q[0]));
        bn = q[1];
      }
      BigInteger yMax = an.multiply(count).add(bn);
      if (yMax.compareTo(mn) < 0) {
        return result;
      }
      BigInteger[] q = yMax.divideAndRemainder(mn);
      count = q[0];
      bn = q[1];
      BigInteger t = mn;
      mn = an;
      an = t;
    }
  }

  private static BigInteger[] floorDivMod(BigInteger a, BigInteger m) {
    BigInteger[] q = a.divideAndRemainder(m);
    if (q[1].signum() < 0) {
      q[0] = q[0].subtract(BigInteger.ONE);
      q[1] = q[1].add(m);
    }
    return q;
  }

  private static BigInteger floorDiv(BigInteger a, BigInteger b) {
    return floorDivMod(a, b)[0];
  }

  private static BigInteger ceilDiv(BigInteger a, BigInteger b) {
    return floorDiv(a.negate(), b).negate();
  }

  private static long clamp(BigInteger value) {
    if (value.bitLength() < 63) {
      return value.longValue();
    }
    return value.signum() > 0 ? Long.MAX_VALUE / 2 : Long.MIN_VALUE / 2;
  }
}
