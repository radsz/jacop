/*
 * Box.java This file is part of JaCoP.
 *
 * <p>JaCoP is a Java Constraint Programming solver.
 *
 * <p>Copyright (C) 2000-2026 Krzysztof Kuchcinski and Radoslaw Szymanek
 *
 * <p>This program is free software: you can redistribute it and/or modify it under the terms of the
 * GNU Affero General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * <p>This program is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY;
 * without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Affero General Public License for more details.
 *
 * <p>Notwithstanding any other provision of this License, the copyright owners of this work
 * supplement the terms of this License with terms prohibiting misrepresentation of the origin of
 * this work and requiring that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license terms is in accordance with
 * Section 7 of GNU Affero General Public License version 3.
 *
 * <p>You should have received a copy of the GNU Affero General Public License along with this
 * program. If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.constraints.diffn;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;

/**
 * Boxes with the same origin variable in every dimension: two of them with positive lengths in all
 * dimensions overlap at that origin, whatever its value, so at most one of them has all its lengths
 * positive, and once one has, each other one has a length 0. The rules that read the origins'
 * bounds see no overlap while the origins are wide, so {@link Nooverlap}, {@link Diffn}, {@link
 * DiffnK}, {@link org.jacop.constraints.Diff2} and {@link org.jacop.constraints.Disjoint} apply
 * this rule when an origin vector repeats.
 */
public final class SameOrigin {

  private SameOrigin() {}

  /**
   * Returns the groups of indices of the boxes that share their origin vector, or null when every
   * box has its own.
   *
   * @param origin origin[i] is the origin vector of box i (variables compared by identity).
   * @return the groups, or null.
   */
  public static int[][] groups(IntVar[][] origin) {
    Map<Identity, List<Integer>> byOrigin = new HashMap<>();
    boolean repeat = false;
    for (int i = 0; i < origin.length; i++) {
      List<Integer> g = byOrigin.computeIfAbsent(new Identity(origin[i]), o -> new ArrayList<>(1));
      g.add(i);
      repeat |= g.size() > 1;
    }
    if (!repeat) {
      return null;
    }
    return byOrigin.values().stream()
        .filter(g -> g.size() > 1)
        .map(g -> g.stream().mapToInt(Integer::intValue).toArray())
        .toArray(int[][]::new);
  }

  /**
   * Applies the rule to each group: fails when two boxes have all their lengths positive, and with
   * one such box sets to 0 the only length of each other box that may be 0.
   *
   * @param store the constraint store.
   * @param groups the groups of {@link #groups}.
   * @param length length[i] is the length vector of box i.
   */
  public static void prune(Store store, int[][] groups, IntVar[][] length) {
    for (int[] group : groups) {
      int solid = -1;
      for (int i : group) {
        if (zeroLength(length[i], -1) < 0) {
          if (solid >= 0) {
            throw Store.failException;
          }
          solid = i;
        }
      }
      if (solid < 0) {
        continue;
      }
      for (int j : group) {
        if (j == solid) {
          continue;
        }
        int d = zeroLength(length[j], -1);
        if (d >= 0 && zeroLength(length[j], d) < 0) {
          IntVar l = length[j][d];
          l.domain.inMax(store.level, l, 0);
        }
      }
    }
  }

  // the first dimension, other than skip, in which the length may be 0 (minimum at most 0), or -1
  private static int zeroLength(IntVar[] length, int skip) {
    for (int d = 0; d < length.length; d++) {
      if (d != skip && length[d].min() <= 0) {
        return d;
      }
    }
    return -1;
  }

  /**
   * Explains, under LCG, a failure (y null) or the atom y &le; 0 on a length by the rule: the lower
   * bounds of the lengths of a box with all lengths positive and of the other lengths of the box
   * whose length y is.
   *
   * @return false when no group implies it.
   */
  static boolean explain(
      AtomicTrail trail,
      int position,
      IntVar y,
      int kind,
      int v,
      int[][] groups,
      IntVar[][] length,
      EntryList out) {
    if (y != null && (kind != AtomicTrail.LE || v != 0)) {
      return false;
    }
    for (int[] group : groups) {
      int solid = -1;
      for (int i : group) {
        if (positiveBefore(trail, position, length[i], -1)) {
          if (y == null && solid >= 0) {
            addLowerBounds(trail, position, length[solid], -1, out);
            addLowerBounds(trail, position, length[i], -1, out);
            return true;
          }
          solid = i;
          if (y != null) {
            break;
          }
        }
      }
      if (y == null || solid < 0) {
        continue;
      }
      for (int j : group) {
        if (j == solid) {
          continue;
        }
        for (int d = 0; d < length[j].length; d++) {
          if (length[j][d] == y && positiveBefore(trail, position, length[j], d)) {
            addLowerBounds(trail, position, length[solid], -1, out);
            addLowerBounds(trail, position, length[j], d, out);
            return true;
          }
        }
      }
    }
    return false;
  }

  // whether the lengths but skip are positive just before the position
  private static boolean positiveBefore(
      AtomicTrail trail, int position, IntVar[] length, int skip) {
    for (int d = 0; d < length.length; d++) {
      if (d != skip && trail.minBefore(length[d], position) <= 0) {
        return false;
      }
    }
    return true;
  }

  private static void addLowerBounds(
      AtomicTrail trail, int position, IntVar[] length, int skip, EntryList out) {
    for (int d = 0; d < length.length; d++) {
      if (d != skip) {
        trail.addLowerBound(length[d], position, out);
      }
    }
  }

  // a vector of variables compared and hashed by identity
  private static final class Identity {
    private final IntVar[] vars;

    Identity(IntVar[] vars) {
      this.vars = vars;
    }

    @Override
    public boolean equals(Object o) {
      if (!(o instanceof Identity other) || other.vars.length != vars.length) {
        return false;
      }
      for (int d = 0; d < vars.length; d++) {
        if (vars[d] != other.vars[d]) {
          return false;
        }
      }
      return true;
    }

    @Override
    public int hashCode() {
      int h = 1;
      for (IntVar v : vars) {
        h = 31 * h + System.identityHashCode(v);
      }
      return h;
    }
  }
}
