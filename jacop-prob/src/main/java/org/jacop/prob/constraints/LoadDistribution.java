/*
 * LoadDistribution.java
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
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.prob.constraints;

import java.math.BigInteger;
import java.util.Arrays;
import java.util.Map;
import java.util.TreeMap;
import org.jacop.prob.dist.Dist;
import org.jacop.prob.num.ProbArith;

/**
 * The distribution of a load {@code sum(i, m[i] * W[i])} of independent random weights with
 * multipliers, truncated to the loads {@code 0..cap}: the mass above cap is dropped, which leaves
 * {@code Pr(load <= t)} exact for every {@code t <= cap}. The probabilities are kept as intervals
 * of doubles, every operation rounded outward, so a comparison with a threshold is either certain
 * or ambiguous; an ambiguous one is decided by {@link #exactAtMost}, on BigInteger numerators.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class LoadDistribution {

  // the largest load kept, at most the length of the arrays minus 1
  int cap;

  // lo[t] <= Pr(load = t) <= hi[t] for t in 0..cap; top is the largest t with hi[t] > 0, and the
  // arrays are 0 above top
  final double[] lo;
  final double[] hi;
  int top;

  private double[] nextLo;
  private double[] nextHi;

  LoadDistribution(int cap) {
    this.cap = cap;
    lo = new double[cap + 1];
    hi = new double[cap + 1];
    nextLo = new double[cap + 1];
    nextHi = new double[cap + 1];
    clear();
  }

  /**
   * Sets the load to 0 with probability 1 over the loads 0..cap, keeping the arrays.
   *
   * @param cap the largest load kept, below the length of the arrays
   */
  void reset(int cap) {
    clear();
    this.cap = cap;
  }

  /** Sets the load to 0 with probability 1. */
  void clear() {
    Arrays.fill(lo, 0, top + 1, 0);
    Arrays.fill(hi, 0, top + 1, 0);
    lo[0] = 1;
    hi[0] = 1;
    top = 0;
  }

  /** Copies another load of the same cap. */
  void copyFrom(LoadDistribution other) {
    Arrays.fill(lo, 0, top + 1, 0);
    Arrays.fill(hi, 0, top + 1, 0);
    System.arraycopy(other.lo, 0, lo, 0, other.top + 1);
    System.arraycopy(other.hi, 0, hi, 0, other.top + 1);
    top = other.top;
  }

  static double down(double d) {
    return d <= 0 ? 0 : Math.nextDown(d);
  }

  static double up(double d) {
    return Math.nextUp(d);
  }

  /**
   * Adds {@code m * W} for a random weight W of non-negative values.
   *
   * @param w the distribution of W
   * @param pLo the lower ends of the probabilities of the values of w
   * @param pHi the upper ends
   * @param m the multiplier, at least 1
   */
  void add(Dist w, double[] pLo, double[] pHi, long m) {
    int newTop = -1;
    int size = w.size();
    // the fields in locals: cap is no longer final, and its load in the loop slowed the loop down
    long limit = cap;
    int last = top;
    double[] toLo = nextLo;
    double[] toHi = nextHi;
    for (int t = 0; t <= last; t++) {
      double l = lo[t];
      double h = hi[t];
      if (h <= 0) {
        continue;
      }
      for (int k = 0; k < size; k++) {
        long s = t + m * w.value(k);
        if (s > limit) {
          break;
        }
        int u = (int) s;
        toLo[u] = down(toLo[u] + down(l * pLo[k]));
        toHi[u] = up(toHi[u] + up(h * pHi[k]));
        newTop = Math.max(newTop, u);
      }
    }
    Arrays.fill(lo, 0, top + 1, 0);
    Arrays.fill(hi, 0, top + 1, 0);
    System.arraycopy(nextLo, 0, lo, 0, newTop + 1);
    System.arraycopy(nextHi, 0, hi, 0, newTop + 1);
    Arrays.fill(nextLo, 0, newTop + 1, 0);
    Arrays.fill(nextHi, 0, newTop + 1, 0);
    top = newTop;
  }

  /**
   * Returns the enclosure {lo, hi} of {@code Pr(load <= t)}.
   *
   * @param t a load, at most cap
   * @param out an array of length 2 that receives the enclosure
   */
  void atMost(long t, double[] out) {
    double l = 0;
    double h = 0;
    long last = Math.min(t, top);
    for (int u = 0; u <= last; u++) {
      l = down(l + lo[u]);
      h = up(h + hi[u]);
    }
    out[0] = Math.max(0, l);
    out[1] = Math.min(1, h);
  }

  /**
   * The cumulative enclosures: cumLo[t] &lt;= Pr(load &lt;= t) &lt;= cumHi[t] for t in 0..top; the
   * enclosures of a load t above top are those of top.
   *
   * @return top
   */
  int cumulative(double[] cumLo, double[] cumHi) {
    double l = 0;
    double h = 0;
    for (int u = 0; u <= top; u++) {
      l = down(l + lo[u]);
      h = up(h + hi[u]);
      cumLo[u] = Math.max(0, l);
      cumHi[u] = Math.min(1, h);
    }
    return top;
  }

  /** The enclosures of the probabilities of the values of a distribution. */
  static double[][] enclosures(Dist w) {
    double[] pLo = new double[w.size()];
    double[] pHi = new double[w.size()];
    for (int k = 0; k < w.size(); k++) {
      double[] e = ProbArith.enclosure(w.weight(k), w.den());
      pLo[k] = e[0];
      pHi[k] = e[1];
    }
    return new double[][] {pLo, pHi};
  }

  /**
   * Compares exactly {@code Pr(sum(i, m[i] * W[i]) <= t)} with {@code num / den}.
   *
   * @param w the distributions, of non-negative values
   * @param m the multipliers, at least 0, of the same length
   * @param count the number of terms used, from the start of w and m
   * @param t the load bound
   * @param num the numerator of the threshold
   * @param den the denominator of the threshold, positive
   * @return the sign of the probability minus the threshold
   */
  static int exactAtMost(Dist[] w, long[] m, int count, long t, long num, long den) {
    if (t < 0) {
      return Long.signum(-num);
    }
    int bound = (int) Math.min(t, Integer.MAX_VALUE - 1L);
    long largest = 0;
    for (int i = 0; i < count && largest <= bound; i++) {
      largest += m[i] * w[i].max();
    }
    BigInteger total = BigInteger.ONE;
    for (int i = 0; i < count; i++) {
      if (m[i] > 0) {
        total = total.multiply(BigInteger.valueOf(w[i].den()));
      }
    }
    BigInteger sum;
    if (sparse(w, m, count, Math.min(largest, bound))) {
      // an array over the loads would not fit, or would be mostly empty: the loads that occur
      sum = BigInteger.ZERO;
      for (BigInteger p : exactMasses(w, m, count, t).values()) {
        sum = sum.add(p);
      }
    } else {
      sum = denseAtMost(w, m, count, bound);
    }
    // sum / total against num / den
    return sum.multiply(BigInteger.valueOf(den)).compareTo(total.multiply(BigInteger.valueOf(num)));
  }

  // the numerator of Pr(sum(i, m[i] * W[i]) <= bound), by an array over the loads 0..bound
  private static BigInteger denseAtMost(Dist[] w, long[] m, int count, int bound) {
    BigInteger[] mass = new BigInteger[] {BigInteger.ONE};
    for (int i = 0; i < count; i++) {
      if (m[i] > 0) {
        mass = convolve(mass, w[i], m[i], bound);
      }
    }
    BigInteger sum = BigInteger.ZERO;
    for (int u = 0; u < mass.length && u <= bound; u++) {
      sum = sum.add(mass[u]);
    }
    return sum;
  }

  // the masses of the loads 0..bound after adding m * W
  private static BigInteger[] convolve(BigInteger[] mass, Dist d, long m, int bound) {
    int size = (int) Math.min((long) mass.length - 1 + m * d.max(), bound) + 1;
    BigInteger[] next = new BigInteger[size];
    Arrays.fill(next, BigInteger.ZERO);
    for (int u = 0; u < mass.length; u++) {
      if (mass[u].signum() == 0) {
        continue;
      }
      for (int k = 0; k < d.size(); k++) {
        long s = u + m * d.value(k);
        if (s >= size) {
          break;
        }
        next[(int) s] = next[(int) s].add(mass[u].multiply(BigInteger.valueOf(d.weight(k))));
      }
    }
    return next;
  }

  /** The largest load range kept in arrays: ten arrays of doubles over it take 1.3 GB. */
  static final int DENSE_LIMIT = 1 << 24;

  // a range below which arrays over the loads are cheap whatever the loads that occur
  static final int SMALL_RANGE = 1 << 10;

  // the sparse form is taken when the loads that occur are at most the range over this ratio
  static final int SPARSE_RATIO = 32;

  /**
   * Whether the loads {@code sum(i, m[i] * W[i])} in 0..range are better kept sparse, over the
   * loads that occur, than in arrays over 0..range: from a range of 2^24, or when the loads that
   * occur are few against the range. The size of the heap plays no part: when many loads occur the
   * sparse form takes more memory and time than the arrays. Both forms give the same answers.
   *
   * @param w the distributions, of non-negative values
   * @param m the multipliers, at least 0, of the same length
   * @param count the number of terms used, from the start of w and m
   * @param range the largest load kept
   * @return true for the sparse form
   */
  static boolean sparse(Dist[] w, long[] m, int count, long range) {
    if (range >= DENSE_LIMIT) {
      return true;
    }
    if (range < SMALL_RANGE) {
      return false;
    }
    return fewLoads(w, m, count, range, range / SPARSE_RATIO);
  }

  /**
   * Whether {@code sum(i, m[i] * W[i])} takes at most limit distinct values in 0..t; it stops as
   * soon as it finds more.
   */
  static boolean fewLoads(Dist[] w, long[] m, int count, long t, long limit) {
    long[] loads = {0};
    int size = 1;
    for (int i = 0; i < count; i++) {
      if (m[i] == 0) {
        continue;
      }
      LoadSet next = new LoadSet();
      Dist d = w[i];
      for (int k = 0; k < size; k++) {
        for (int v = 0; v < d.size(); v++) {
          long s = loads[k] + m[i] * d.value(v);
          if (s > t) {
            break;
          }
          next.add(s);
        }
        if (next.size > limit) {
          return false;
        }
      }
      loads = next.values;
      size = next.size;
    }
    return true;
  }

  // a set of non-negative longs, open addressing, with its values in insertion order
  private static final class LoadSet {
    long[] table = new long[64];
    long[] values = new long[32];
    int size;

    LoadSet() {
      Arrays.fill(table, -1);
    }

    void add(long v) {
      int mask = table.length - 1;
      int h = Long.hashCode(v * 0x9E3779B97F4A7C15L) & mask;
      while (table[h] >= 0) {
        if (table[h] == v) {
          return;
        }
        h = h + 1 & mask;
      }
      table[h] = v;
      if (size == values.length) {
        values = Arrays.copyOf(values, 2 * size);
      }
      values[size++] = v;
      if (2 * size > table.length) {
        table = new long[2 * table.length];
        Arrays.fill(table, -1);
        int grown = table.length - 1;
        for (int k = 0; k < size; k++) {
          int g = Long.hashCode(values[k] * 0x9E3779B97F4A7C15L) & grown;
          while (table[g] >= 0) {
            g = g + 1 & grown;
          }
          table[g] = values[k];
        }
      }
    }
  }

  /**
   * Returns the exact distribution of {@code sum(i, m[i] * W[i])} on the loads at most t, as the
   * numerators over the product of the denominators of the terms with {@code m[i] > 0}, keyed by
   * the loads that have a positive probability.
   *
   * @param w the distributions, of non-negative values
   * @param m the multipliers, at least 0, of the same length
   * @param count the number of terms used, from the start of w and m
   * @param t the load bound
   * @return the numerators of the loads 0..t that can occur
   */
  static TreeMap<Long, BigInteger> exactMasses(Dist[] w, long[] m, int count, long t) {
    TreeMap<Long, BigInteger> mass = new TreeMap<>();
    if (t < 0) {
      return mass;
    }
    mass.put(0L, BigInteger.ONE);
    for (int i = 0; i < count; i++) {
      if (m[i] == 0) {
        continue;
      }
      Dist d = w[i];
      TreeMap<Long, BigInteger> next = new TreeMap<>();
      for (Map.Entry<Long, BigInteger> e : mass.entrySet()) {
        for (int k = 0; k < d.size(); k++) {
          long s = e.getKey() + m[i] * d.value(k);
          if (s > t) {
            break;
          }
          next.merge(s, e.getValue().multiply(BigInteger.valueOf(d.weight(k))), BigInteger::add);
        }
      }
      mass = next;
    }
    return mass;
  }
}
