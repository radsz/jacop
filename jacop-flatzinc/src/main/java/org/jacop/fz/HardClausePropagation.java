/*
 * HardClausePropagation.java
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

package org.jacop.fz;

import java.util.Arrays;
import java.util.List;

/**
 * Unit propagation over the hard clauses of a {@link MaxSatModel}, from its unit clauses, with a
 * queue of the literals made true and occurrence lists: each literal's clauses are visited once,
 * and a clause is scanned for its last literal once, so the work is linear in the size of the
 * clauses. It tells whether the hard clauses fail at the root, where they have no assignment.
 *
 * <p>Literals are those of the local search: {@code 2 * v} for variable v and {@code 2 * v + 1} for
 * its negation.
 */
final class HardClausePropagation {

  // the clauses, each literal once
  private final int[][] clauses;
  // the clauses of each literal, from start[l] to start[l + 1] in occurrences
  private final int[] start;
  private final int[] occurrences;
  // the literals of each clause not yet false, and whether a literal of it is true
  private final int[] open;
  private final boolean[] satisfied;
  // 0 for an open variable, 1 when it is true, 2 when it is false
  private final byte[] value;
  private final int[] queue;
  private int tail;

  private HardClausePropagation(List<int[]> given, int vars) {
    int literals = 2 * vars;
    clauses = distinctLiterals(given, literals);
    start = new int[literals + 1];
    for (int[] c : clauses) {
      for (int l : c) {
        start[l + 1]++;
      }
    }
    for (int l = 0; l < literals; l++) {
      start[l + 1] += start[l];
    }
    occurrences = new int[start[literals]];
    int[] fill = Arrays.copyOf(start, literals);
    open = new int[clauses.length];
    for (int k = 0; k < clauses.length; k++) {
      int[] c = clauses[k];
      open[k] = c.length;
      for (int l : c) {
        occurrences[fill[l]++] = k;
      }
    }
    satisfied = new boolean[clauses.length];
    value = new byte[vars];
    queue = new int[vars];
  }

  // a repeated literal would count twice among the open literals of its clause
  private static int[][] distinctLiterals(List<int[]> given, int literals) {
    int[][] distinct = new int[given.size()][];
    int[] seen = new int[literals];
    for (int k = 0; k < distinct.length; k++) {
      int[] c = given.get(k);
      int[] d = new int[c.length];
      int size = 0;
      for (int l : c) {
        if (seen[l] != k + 1) {
          seen[l] = k + 1;
          d[size++] = l;
        }
      }
      distinct[k] = size == c.length ? d : Arrays.copyOf(d, size);
    }
    return distinct;
  }

  /**
   * Whether unit propagation over the clauses ends in a conflict: then they have no assignment.
   *
   * @param clauses the clauses, as literals of the variables 0..vars-1
   * @param vars the number of variables
   * @return true when an empty clause is given or unit propagation falsifies a clause
   */
  static boolean fails(List<int[]> clauses, int vars) {
    for (int[] c : clauses) {
      if (c.length == 0) {
        return true;
      }
    }
    return new HardClausePropagation(clauses, vars).propagate();
  }

  private boolean propagate() {
    for (int[] c : clauses) {
      if (c.length == 1 && !assign(c[0])) {
        return true;
      }
    }
    for (int head = 0; head < tail; head++) {
      int lit = queue[head];
      for (int i = start[lit]; i < start[lit + 1]; i++) {
        satisfied[occurrences[i]] = true;
      }
      int negation = lit ^ 1;
      for (int i = start[negation]; i < start[negation + 1]; i++) {
        if (falsified(occurrences[i])) {
          return true;
        }
      }
    }
    return false;
  }

  // a literal of clause k became false: true when the clause is then false
  private boolean falsified(int k) {
    if (satisfied[k]) {
      return false;
    }
    open[k]--;
    if (open[k] == 0) {
      return true;
    }
    if (open[k] > 1) {
      return false;
    }
    int last = openLiteral(clauses[k]);
    return last < 0 || !assign(last);
  }

  // the literal of the clause that is not false, or -1 when all are, those still in the queue too
  private int openLiteral(int[] c) {
    for (int l : c) {
      if (value[l >> 1] != falseValue(l)) {
        return l;
      }
    }
    return -1;
  }

  private static byte falseValue(int l) {
    return (byte) ((l & 1) == 0 ? 2 : 1);
  }

  // makes the literal true: false when it is false already
  private boolean assign(int l) {
    int v = l >> 1;
    byte want = (byte) ((l & 1) == 0 ? 1 : 2);
    if (value[v] == 0) {
      value[v] = want;
      queue[tail++] = l;
      return true;
    }
    return value[v] == want;
  }
}
