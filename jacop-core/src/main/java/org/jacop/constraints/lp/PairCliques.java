/*
 * PairCliques.java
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

package org.jacop.constraints.lp;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import org.jacop.core.IntVar;
import org.jacop.lcg.LinearForm;

/**
 * Merges the rows that forbid two 0/1 literals together into rows over cliques of such literals.
 *
 * <p>A row over two 0/1 variables that holds unless both of its raising literals are 1 (such as
 * {@code x + y <= 1} or {@code x - y <= 0}) is the conflict of those two literals. The conflicts
 * make a graph; a set of literals that conflict pairwise gives the row {@code sum of the literals
 * <= 1}, which implies the rows of all its pairs and is much stronger in the LP: pairwise conflicts
 * of k literals allow k / 2 in the relaxation, the clique row 1. Models state shifts that overlap,
 * or tasks that share a time, pair by pair (roster-shifts-bool: 25,776 pair rows, the root bound at
 * 9,722 for the optimum 5,281, and 5,281 with the cliques of each time point).
 *
 * <p>Each conflict not yet covered grows a maximal clique, greedily over the literals that conflict
 * with both of its literals, the most conflicting first. The pair rows covered by a clique of three
 * or more literals are replaced by the clique rows; the others stay.
 *
 * <p>Longer rows over 0/1 variables state conflicts too, when asked: two literals whose weights
 * together exceed the slack of the row cannot both hold, as in the conflict graphs of integer
 * programming (A. Atamtürk, G. L. Nemhauser and M. W. P. Savelsbergh, Conflict graphs in solving
 * integer programming problems, European Journal of Operational Research 121(1), 2000; S. S. Brito
 * and H. G. Santos, Preprocessing and cutting planes with conflict graphs, Computers &amp;
 * Operations Research 128, 2021). Such a conflict is no row of its own, so the LP may break it: an
 * indicator row {@code x1 + ... + x5 <= 5 z} allows z = 1/5 with one x at 1, and {@code a + b + 3 c
 * + 3 d + 3 e <= 5} allows c = d = 5/6. The cliques that join the conflicts of both, {@code c + d +
 * e + (1 - z) <= 1}, and the conflicts no clique covers, {@code a <= z}, are rows the LP keeps: on
 * the Pseudo-Boolean 2006 neos1 (MIPLIB neos1 in 0/1 form) they raise the root bound from 5.6 to
 * 18, for the optimum 19.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class PairCliques {

  // the most literals in one clique, and in all the cliques together
  private static final int MAX_CLIQUE = 1_000;
  private static final long MAX_ENTRIES = 2_000_000;

  // the most conflicts read from rows of three or more variables, over all of them
  private static final int MAX_ROW_CONFLICTS = 200_000;

  // whether the rows of the conflicts read from longer rows are further rows, tried by the LP at
  // its first solve, rather than rows of the relaxation (org.jacop.lp.rowConflictsTried)
  private static final boolean READ_TRIED =
      !"false".equals(System.getProperty("org.jacop.lp.rowConflictsTried"));

  /** The rows, with the clique rows in place of the pair rows they cover. */
  final List<LinearForm> rows;

  /** The further rows, without the pair rows the cliques cover. */
  final List<LinearForm> further;

  /** The number of clique rows of three or more literals. */
  final int cliques;

  private PairCliques(List<LinearForm> rows, List<LinearForm> further, int cliques) {
    this.rows = rows;
    this.further = further;
    this.cliques = cliques;
  }

  /**
   * Returns the rows with the conflicts of pairs of 0/1 literals merged into cliques. The conflicts
   * come from both lists; the clique rows join the rows, since they hold wherever the pair rows
   * they cover do.
   *
   * @param given the rows; not changed
   * @param others further rows, such as the linearised rows of other constraints; not changed
   * @return the rows, the further rows and the number of clique rows
   */
  static PairCliques merge(List<LinearForm> given, List<LinearForm> others) {
    return merge(given, others, false);
  }

  /**
   * Returns the rows with the conflicts of pairs of 0/1 literals merged into cliques, as {@link
   * #merge(List, List)}; with {@code rowConflicts} the conflicts that rows over three or more
   * variables state join them, and those that no clique covers become pair rows.
   *
   * @param given the rows; not changed
   * @param others further rows, such as the linearised rows of other constraints; not changed
   * @param rowConflicts whether to read the conflicts of longer rows too
   * @return the rows, the further rows and the number of clique rows
   */
  static PairCliques merge(List<LinearForm> given, List<LinearForm> others, boolean rowConflicts) {
    List<LinearForm> forms = new ArrayList<>(given);
    forms.addAll(others);
    Map<IntVar, Integer> column = new IdentityHashMap<>();
    List<IntVar> vars = new ArrayList<>();
    // the conflict of each pair row, as two literals: 2 j for x_j = 1, 2 j + 1 for x_j = 0
    int[][] pair = new int[forms.size()][];
    LongSet edges = new LongSet();
    LongSet all = new LongSet();
    for (int i = 0; i < forms.size(); i++) {
      int[] p = conflict(forms.get(i), column, vars);
      if (p != null) {
        edges.add(key(p[0], p[1]));
        all.add(key(p[0], p[1]));
        pair[i] = p;
      }
    }
    // the conflicts of the longer rows (not of the further rows) that no pair row states
    List<int[]> read = new ArrayList<>();
    if (rowConflicts) {
      for (int i = 0; i < given.size() && read.size() < MAX_ROW_CONFLICTS; i++) {
        if (pair[i] == null) {
          rowConflicts(forms.get(i), column, vars, all, read);
        }
      }
    }
    int literals = 2 * vars.size();
    LongSet covered = new LongSet();
    List<int[]> found = new ArrayList<>();
    long[] entries = new long[1];
    if (edges.size() >= 3) {
      int[][] neighbours = neighbours(literals, Arrays.asList(pair), List.of());
      cover(
          Arrays.asList(pair),
          neighbours,
          new Conflicts(neighbours, edges),
          covered,
          null,
          found,
          entries);
    }
    // the cliques grown from the conflicts read join the rows, while the pair rows stay as the
    // cliques of the pair rows alone leave them: on mqueens the conflicts read let the pair rows
    // the LP had left out (1,546 further rows) merge into 1,429 clique rows that it solved at
    // every node, 5 s to more than 120 s
    LongSet readCovered = new LongSet();
    int fromRows = found.size();
    if (!read.isEmpty()) {
      int[][] neighbours = neighbours(literals, Arrays.asList(pair), read);
      cover(read, neighbours, new Conflicts(neighbours, all), readCovered, covered, found, entries);
    }
    if (found.isEmpty() && read.isEmpty()) {
      return new PairCliques(given, others, 0);
    }
    List<LinearForm> rows = new ArrayList<>();
    List<LinearForm> further = new ArrayList<>();
    for (int i = 0; i < forms.size(); i++) {
      int[] p = pair[i];
      if (p == null || !covered.contains(key(p[0], p[1]))) {
        (i < given.size() ? rows : further).add(forms.get(i));
      }
    }
    // the rows of the conflicts read are further rows: the LP tries them at its first solve and
    // keeps them for the bound they raise, on probation in search (2014 mqueens n11: 68 such rows
    // raise the root bound from 0 to 1.2 of the optimum 5 and made every solve dearer, so that
    // free search left lazy clause generation for search without learning at its speed check,
    // 8 s to 40 s)
    List<LinearForm> readRows = READ_TRIED ? further : rows;
    for (int k = 0; k < found.size(); k++) {
      (k < fromRows ? rows : readRows).add(row(found.get(k), vars));
    }
    for (int[] p : read) {
      if (!covered.contains(key(p[0], p[1])) && !readCovered.contains(key(p[0], p[1]))) {
        readRows.add(row(p, vars));
      }
    }
    return new PairCliques(rows, further, found.size());
  }

  // the conflicting literals of each literal, without repeats, in the order grow tries them: more
  // neighbours first, then by literal
  private static int[][] neighbours(int literals, List<int[]> pairs, List<int[]> read) {
    List<List<Integer>> adjacent = new ArrayList<>(literals);
    for (int l = 0; l < literals; l++) {
      adjacent.add(new ArrayList<>());
    }
    for (List<int[]> list : List.of(pairs, read)) {
      for (int[] p : list) {
        if (p != null) {
          adjacent.get(p[0]).add(p[1]);
          adjacent.get(p[1]).add(p[0]);
        }
      }
    }
    // pair rows that state the same conflict twice add the literal twice: once is enough
    int[][] neighbours = new int[literals][];
    for (int l = 0; l < literals; l++) {
      neighbours[l] = adjacent.get(l).stream().mapToInt(Integer::intValue).distinct().toArray();
    }
    Integer[] boxed = new Integer[0];
    for (int l = 0; l < literals; l++) {
      int[] list = neighbours[l];
      if (boxed.length < list.length) {
        boxed = new Integer[list.length];
      }
      for (int k = 0; k < list.length; k++) {
        boxed[k] = list[k];
      }
      Arrays.sort(
          boxed,
          0,
          list.length,
          (a, b) ->
              neighbours[a].length != neighbours[b].length
                  ? Integer.compare(neighbours[b].length, neighbours[a].length)
                  : Integer.compare(a, b));
      for (int k = 0; k < list.length; k++) {
        list[k] = boxed[k];
      }
    }
    return neighbours;
  }

  // grows a clique from each conflict of seeds in neither covered nor done (if any); the cliques of
  // three or more literals join found and their pairs covered
  private static void cover(
      List<int[]> seeds,
      int[][] neighbours,
      Conflicts conflicts,
      LongSet covered,
      LongSet done,
      List<int[]> found,
      long[] entries) {
    for (int i = 0; i < seeds.size() && entries[0] < MAX_ENTRIES; i++) {
      int[] p = seeds.get(i);
      if (p == null
          || covered.contains(key(p[0], p[1]))
          || done != null && done.contains(key(p[0], p[1]))) {
        continue;
      }
      int[] clique = grow(p[0], p[1], neighbours, conflicts);
      if (clique.length < 3) {
        continue;
      }
      for (int a = 0; a < clique.length; a++) {
        for (int b = a + 1; b < clique.length; b++) {
          covered.add(key(clique[a], clique[b]));
        }
      }
      found.add(clique);
      entries[0] += clique.length;
    }
  }

  /**
   * The conflicts between literals: bit sets of the neighbours when they take at most {@link
   * #MAX_BITS} bits, the set of the edges otherwise.
   */
  private static final class Conflicts {

    private static final long MAX_BITS = 64L << 20;

    private final LongSet edges;

    private final long[][] bits;

    Conflicts(int[][] neighbours, LongSet edges) {
      this.edges = edges;
      int literals = neighbours.length;
      int words = (literals + 63) >>> 6;
      if ((long) literals * words * 64 <= MAX_BITS) {
        bits = new long[literals][words];
        for (int l = 0; l < literals; l++) {
          for (int w : neighbours[l]) {
            bits[l][w >>> 6] |= 1L << w;
          }
        }
      } else {
        bits = null;
      }
    }

    boolean contains(int a, int b) {
      return bits != null ? (bits[a][b >>> 6] & (1L << b)) != 0 : edges.contains(key(a, b));
    }
  }

  // a maximal clique with the conflict of u and v, greedily over their common neighbours, those
  // with more neighbours first
  private static int[] grow(int u, int v, int[][] neighbours, Conflicts conflicts) {
    List<Integer> clique = new ArrayList<>(List.of(u, v));
    int[] candidates = neighbours[u].length <= neighbours[v].length ? neighbours[u] : neighbours[v];
    int other = candidates == neighbours[u] ? v : u;
    for (int w : candidates) {
      if (clique.size() >= MAX_CLIQUE) {
        break;
      }
      if (w == other || !conflicts.contains(w, other)) {
        continue;
      }
      boolean all = true;
      for (int c : clique) {
        if (c == (w ^ 1) || !conflicts.contains(w, c)) {
          all = false;
          break;
        }
      }
      if (all) {
        clique.add(w);
      }
    }
    return clique.stream().mapToInt(Integer::intValue).toArray();
  }

  // sum of the literals <= 1, as sum of the positive ones minus the negative ones <= 1 - negatives
  private static LinearForm row(int[] clique, List<IntVar> vars) {
    int[] ls = clique.clone();
    Arrays.sort(ls);
    IntVar[] xs = new IntVar[ls.length];
    long[] ws = new long[ls.length];
    long c = 1;
    for (int q = 0; q < ls.length; q++) {
      xs[q] = vars.get(ls[q] >> 1);
      if ((ls[q] & 1) == 0) {
        ws[q] = 1;
      } else {
        ws[q] = -1;
        c--;
      }
    }
    return new LinearForm(xs, ws, c, LinearForm.LE);
  }

  // the two literals whose conflict the row is, or null when it is not the conflict of two
  // literals; fixed variables count as constants (FlatZinc states x + y <= 1 as x + y - one <= 0)
  private static int[] conflict(LinearForm f, Map<IntVar, Integer> column, List<IntVar> vars) {
    if (f.relation() != LinearForm.LE && f.relation() != LinearForm.GE) {
      return null;
    }
    IntVar[] xs = f.vars();
    long[] ws = f.weights();
    // as sign * sum w x <= b
    long sign = f.relation() == LinearForm.LE ? 1 : -1;
    long b = sign * f.c();
    IntVar[] free = new IntVar[2];
    long[] a = new long[2];
    int count = 0;
    try {
      for (int k = 0; k < xs.length; k++) {
        IntVar x = xs[k];
        long w = Math.multiplyExact(sign, ws[k]);
        if (x.singleton()) {
          b = Math.subtractExact(b, Math.multiplyExact(w, x.value()));
        } else if (w != 0) {
          if (count == 2 || x.min() != 0 || x.max() != 1) {
            return null;
          }
          free[count] = x;
          a[count++] = w;
        }
      }
    } catch (ArithmeticException _) {
      return null;
    }
    if (count != 2 || free[0] == free[1]) {
      return null;
    }
    long least = Math.min(0, a[0]) + Math.min(0, a[1]);
    // each raising literal alone is allowed, the two together are not
    if (least + Math.abs(a[0]) > b
        || least + Math.abs(a[1]) > b
        || least + Math.abs(a[0]) + Math.abs(a[1]) <= b) {
      return null;
    }
    int[] p = new int[2];
    for (int k = 0; k < 2; k++) {
      int j =
          column.computeIfAbsent(
              free[k],
              x -> {
                vars.add(x);
                return vars.size() - 1;
              });
      p[k] = a[k] > 0 ? 2 * j : 2 * j + 1;
    }
    return p;
  }

  /**
   * Adds the conflicts that a row over three or more variables states, as pairs of literals, to
   * {@code read} and {@code edges}, except those already in {@code edges}. Written as {@code sum
   * a_k l_k + rest <= b} over the literals {@code l_k} of its 0/1 variables with positive weights,
   * two literals conflict when their weights together exceed the slack, b less the least value of
   * the rest; a literal whose weight alone exceeds it is one propagation fixes, and joins none.
   * Equality rows are read in both directions.
   */
  private static void rowConflicts(
      LinearForm f,
      Map<IntVar, Integer> column,
      List<IntVar> vars,
      LongSet edges,
      List<int[]> read) {
    if (f.relation() == LinearForm.EQ) {
      rowConflicts(f, 1, column, vars, edges, read);
      rowConflicts(f, -1, column, vars, edges, read);
    } else if (f.relation() == LinearForm.LE) {
      rowConflicts(f, 1, column, vars, edges, read);
    } else if (f.relation() == LinearForm.GE) {
      rowConflicts(f, -1, column, vars, edges, read);
    }
  }

  // the conflicts of sign * sum w x <= sign * c
  private static void rowConflicts(
      LinearForm f,
      long sign,
      Map<IntVar, Integer> column,
      List<IntVar> vars,
      LongSet edges,
      List<int[]> read) {
    IntVar[] xs = f.vars();
    long[] ws = f.weights();
    IntVar[] free = new IntVar[xs.length];
    long[] a = new long[xs.length];
    int count = 0;
    long slack;
    try {
      slack = Math.multiplyExact(sign, f.c());
      for (int k = 0; k < xs.length; k++) {
        IntVar x = xs[k];
        long w = Math.multiplyExact(sign, ws[k]);
        if (w == 0) {
          continue;
        }
        long low =
            Math.min(Math.multiplyExact(w, (long) x.min()), Math.multiplyExact(w, (long) x.max()));
        slack = Math.subtractExact(slack, low);
        if (!x.singleton() && x.min() == 0 && x.max() == 1) {
          free[count] = x;
          a[count++] = w;
        }
      }
    } catch (ArithmeticException _) {
      return;
    }
    if (count < 3 || slack < 0) {
      return;
    }
    // the literals by weight, largest first: the partners of each one are a prefix
    Integer[] order = new Integer[count];
    for (int k = 0; k < count; k++) {
      order[k] = k;
    }
    long[] weight = new long[count];
    for (int k = 0; k < count; k++) {
      weight[k] = Math.abs(a[k]);
    }
    Arrays.sort(order, (p, q) -> Long.compare(weight[q], weight[p]));
    if (weight[order[0]] + weight[order[1]] <= slack) {
      return;
    }
    // a row that is a clique row already, sum of its literals <= 1, gives no clique the LP lacks
    if (weight[order[0]] == slack && weight[order[count - 1]] == slack) {
      return;
    }
    for (int p = 0; p < count && read.size() < MAX_ROW_CONFLICTS; p++) {
      int i = order[p];
      if (weight[i] > slack) {
        continue;
      }
      for (int q = p + 1; q < count; q++) {
        int j = order[q];
        if (weight[i] + weight[j] <= slack) {
          break;
        }
        if (free[i] == free[j]) {
          continue;
        }
        int u = literal(free[i], a[i], column, vars);
        int v = literal(free[j], a[j], column, vars);
        if (!edges.contains(key(u, v))) {
          edges.add(key(u, v));
          read.add(new int[] {u, v});
        }
        if (read.size() >= MAX_ROW_CONFLICTS) {
          return;
        }
      }
    }
  }

  // the literal of a 0/1 variable that raises a row: 2 j for weight > 0 (x_j = 1), 2 j + 1 else
  private static int literal(IntVar x, long w, Map<IntVar, Integer> column, List<IntVar> vars) {
    int j =
        column.computeIfAbsent(
            x,
            y -> {
              vars.add(y);
              return vars.size() - 1;
            });
    return w > 0 ? 2 * j : 2 * j + 1;
  }

  /**
   * A set of non-negative longs with open addressing: the pair keys of models with millions of pair
   * rows (MaxSAT 2021 haplotyping-pedigrees) were boxed in hash maps, 5 s of the 18 s the
   * relaxation took to build.
   */
  private static final class LongSet {

    private static final long EMPTY = -1L;

    private long[] keys = newTable(16);

    private int size;

    private static long[] newTable(int capacity) {
      long[] t = new long[capacity];
      Arrays.fill(t, EMPTY);
      return t;
    }

    private static int slot(long key, int mask) {
      long h = key * 0x9E3779B97F4A7C15L;
      return (int) (h ^ (h >>> 32)) & mask;
    }

    int size() {
      return size;
    }

    boolean contains(long key) {
      int mask = keys.length - 1;
      for (int i = slot(key, mask); ; i = (i + 1) & mask) {
        long k = keys[i];
        if (k == key) {
          return true;
        }
        if (k == EMPTY) {
          return false;
        }
      }
    }

    void add(long key) {
      if (2 * (size + 1) > keys.length) {
        long[] old = keys;
        keys = newTable(2 * old.length);
        size = 0;
        for (long k : old) {
          if (k != EMPTY) {
            insert(k);
          }
        }
      }
      insert(key);
    }

    private void insert(long key) {
      int mask = keys.length - 1;
      for (int i = slot(key, mask); ; i = (i + 1) & mask) {
        long k = keys[i];
        if (k == key) {
          return;
        }
        if (k == EMPTY) {
          keys[i] = key;
          size++;
          return;
        }
      }
    }
  }

  private static long key(int a, int b) {
    return a < b ? ((long) a << 32) | b : ((long) b << 32) | a;
  }
}
