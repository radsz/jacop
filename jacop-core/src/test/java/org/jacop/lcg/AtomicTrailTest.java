/*
 * AtomicTrailTest.java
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

package org.jacop.lcg;

import static org.assertj.core.api.Assertions.assertThat;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.Function;
import java.util.function.Predicate;
import org.jacop.constraints.AbsXeqY;
import org.jacop.constraints.AllEqual;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.Alternative;
import org.jacop.constraints.ArgMax;
import org.jacop.constraints.AtLeast;
import org.jacop.constraints.AtMost;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.GCC;
import org.jacop.constraints.LexChain;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.LinearIntDom;
import org.jacop.constraints.Max;
import org.jacop.constraints.Member;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Span;
import org.jacop.constraints.SumWeight;
import org.jacop.constraints.Values;
import org.jacop.constraints.XdivYeqZ;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XexpYeqZ;
import org.jacop.constraints.XlteqY;
import org.jacop.constraints.XmodYeqZ;
import org.jacop.constraints.XmulYeqZ;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.constraints.XplusCneqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.cumulative.CumulativeOptional;
import org.jacop.constraints.cumulative.CumulativeUnary;
import org.jacop.constraints.cumulative.CumulativeUnaryOptional;
import org.jacop.constraints.cumulative.Reservoir;
import org.jacop.constraints.diffn.Diffn;
import org.jacop.constraints.knapsack.KnapsackDP;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.SmallDenseDomain;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;

/**
 * Tests the atomic trail: after every propagation the atoms rebuild every current domain from the
 * initial one, and both the generic and the explained reason of every propagated atom imply it
 * under the constraint's relation (checked by enumerating the box the reason allows).
 */
class AtomicTrailTest {

  private record Model(Constraint constraint, Predicate<int[]> relation, IntVar[] vars) {}

  // whether tasks starting at start, with the lengths and uses, never load more than limit
  private static boolean fitsUnder(int[] start, int[] length, int[] use, int limit) {
    for (int k = 0; k < start.length; k++) {
      int load = 0;
      for (int j = 0; j < start.length; j++) {
        if (start[j] <= start[k] && start[k] < start[j] + length[j]) {
          load += use[j];
        }
      }
      if (load > limit) {
        return false;
      }
    }
    return true;
  }

  private static IntVar newVar(Store store, String name, Random rnd) {
    IntVar x = new IntVar(store, name, -4 + rnd.nextInt(3), 3 + rnd.nextInt(3));
    for (int k = rnd.nextInt(3); k > 0; k--) {
      int v = x.min() + 1 + rnd.nextInt(Math.max(1, x.max() - x.min() - 1));
      if (v < x.max()) {
        x.domain.subtractAdapt(v);
        x.refreshBounds();
      }
    }
    return x;
  }

  private static List<Function<Store, Model>> models(Random rnd) {
    List<Function<Store, Model>> m = new ArrayList<>();
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), newVar(s, "z", rnd)};
          return new Model(new XplusYeqZ(v[0], v[1], v[2]), t -> t[0] + t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), newVar(s, "z", rnd)};
          return new Model(new XmulYeqZ(v[0], v[1], v[2]), t -> t[0] * t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "z", rnd)};
          return new Model(new XmulYeqZ(v[0], v[0], v[1]), t -> t[0] * t[0] == t[1], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), new IntVar(s, "b", 0, 1), newVar(s, "z", rnd)};
          return new Model(new XmulYeqZ(v[0], v[1], v[2]), t -> t[0] * t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), newVar(s, "z", rnd)};
          return new Model(
              new XdivYeqZ(v[0], v[1], v[2]), t -> t[1] != 0 && t[0] / t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), newVar(s, "z", rnd)};
          return new Model(
              new XmodYeqZ(v[0], v[1], v[2]), t -> t[1] != 0 && t[0] % t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), newVar(s, "z", rnd)};
          return new Model(new XexpYeqZ(v[0], v[1], v[2]), AtomicTrailTest::pow, v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "d", rnd)
          };
          int[] w = {2, -3, 1, 1};
          return new Model(
              new LinearInt(v, w, "<=", 1), t -> 2 * t[0] - 3 * t[1] + t[2] + t[3] <= 1, v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd)};
          int[] w = {1, 2, -1};
          return new Model(new LinearInt(v, w, "==", 0), t -> t[0] + 2 * t[1] - t[2] == 0, v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd)};
          int[] w = {2, 3, -1};
          return new Model(new SumWeight(v, w, 1), t -> 2 * t[0] + 3 * t[1] - t[2] == 1, v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd)};
          int[] w = {2, 3, -1};
          return new Model(
              new LinearIntDom(v, w, "==", 1), t -> 2 * t[0] + 3 * t[1] - t[2] == 1, v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "d", rnd)
          };
          return new Model(new Alldistinct(v), AtomicTrailTest::distinct, v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "d", rnd)
          };
          return new Model(new Alldiff(v), AtomicTrailTest::distinct, v);
        });
    m.add(
        s -> {
          IntVar[] v = {new IntVar(s, "i", 1, 5), newVar(s, "v", rnd)};
          int[] list = {3, -2, 0, 3, 1};
          return new Model(
              new ElementInteger(v[0], list, v[1], 0),
              t -> t[0] >= 1 && t[0] <= 5 && list[t[0] - 1] == t[1],
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd)};
          return new Model(new AbsXeqY(v[0], v[1], true), t -> Math.abs(t[0]) == t[1], v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "m", rnd)
          };
          return new Model(
              new Max(new IntVar[] {v[0], v[1], v[2]}, v[3]),
              t -> Math.max(t[0], Math.max(t[1], t[2])) == t[3],
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd)};
          return new Model(new XneqY(v[0], v[1]), t -> t[0] != t[1], v);
        });
    // shifts and element over variables explain disjoint ranges by the bounds that separate them
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd)};
          return new Model(new XeqY(v[0], v[1]), t -> t[0] == t[1], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "z", rnd)};
          return new Model(new XplusCeqZ(v[0], 2, v[1]), t -> t[0] + 2 == t[1], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd)};
          return new Model(new XplusYeqC(v[0], v[1], 1), t -> t[0] + t[1] == 1, v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "z", rnd)};
          return new Model(new XplusCneqZ(v[0], -1, v[1]), t -> t[0] - 1 != t[1], v);
        });
    for (boolean fast : new boolean[] {false, true}) {
      m.add(
          s -> {
            IntVar[] v = {
              new IntVar(s, "i", 0, 4),
              newVar(s, "a", rnd),
              newVar(s, "b", rnd),
              newVar(s, "c", rnd),
              newVar(s, "d", rnd),
              newVar(s, "v", rnd)
            };
            IntVar[] list = {v[1], v[2], v[3], v[4]};
            Constraint c =
                fast
                    ? new ElementVariableFast(v[0], list, v[5], 0)
                    : new ElementVariable(v[0], list, v[5], 0);
            return new Model(c, t -> t[0] >= 1 && t[0] <= 4 && t[t[0]] == t[5], v);
          });
    }
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "x", rnd), newVar(s, "y", rnd), new BooleanVar(s, "b")};
          return new Model(
              new Reified(new XlteqY(v[0], v[1]), (BooleanVar) v[2]),
              t -> (t[0] <= t[1]) == (t[2] == 1),
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            new BooleanVar(s, "a"),
            new BooleanVar(s, "b"),
            new BooleanVar(s, "c"),
            newVar(s, "x", rnd)
          };
          int[] w = {1, 2, 1, -1};
          return new Model(new LinearInt(v, w, "==", 0), t -> t[0] + 2 * t[1] + t[2] == t[3], v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "d", rnd)
          };
          int[] d = {
            2 + rnd.nextInt(3), 2 + rnd.nextInt(3), 2 + rnd.nextInt(3), 2 + rnd.nextInt(3)
          };
          int[] r = {
            1 + rnd.nextInt(2), 1 + rnd.nextInt(2), 1 + rnd.nextInt(2), 1 + rnd.nextInt(2)
          };
          int limit = 2;
          IntVar[] durations = new IntVar[4];
          IntVar[] resources = new IntVar[4];
          for (int k = 0; k < 4; k++) {
            durations[k] = new IntVar(s, d[k], d[k]);
            resources[k] = new IntVar(s, r[k], r[k]);
          }
          Predicate<int[]> fits =
              t -> {
                for (int time = -10; time < 12; time++) {
                  int load = 0;
                  for (int k = 0; k < 4; k++) {
                    if (t[k] <= time && time < t[k] + d[k]) {
                      load += r[k];
                    }
                  }
                  if (load > limit) {
                    return false;
                  }
                }
                return true;
              };
          return new Model(
              new Cumulative(v, durations, resources, new IntVar(s, limit, limit)), fits, v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd),
            newVar(s, "b", rnd),
            newVar(s, "c", rnd),
            new IntVar(s, "limit", 1, 2),
            new IntVar(s, "use", 1, 2)
          };
          int[] d = {2 + rnd.nextInt(3), 2 + rnd.nextInt(3), 2 + rnd.nextInt(3)};
          IntVar[] durations = new IntVar[3];
          IntVar[] resources = {v[4], new IntVar(s, 1, 1), new IntVar(s, 1, 1)};
          for (int k = 0; k < 3; k++) {
            durations[k] = new IntVar(s, d[k], d[k]);
          }
          Predicate<int[]> fits =
              t -> {
                for (int time = -10; time < 12; time++) {
                  int load = 0;
                  for (int k = 0; k < 3; k++) {
                    if (t[k] <= time && time < t[k] + d[k]) {
                      load += k == 0 ? t[4] : 1;
                    }
                  }
                  if (load > t[3]) {
                    return false;
                  }
                }
                return true;
              };
          return new Model(
              new Cumulative(Arrays.copyOf(v, 3), durations, resources, v[3]), fits, v);
        });
    m.add(
        s -> {
          // a variable duration and a variable resource use, tasks using most of the limit
          IntVar[] v = {
            newVar(s, "a", rnd),
            newVar(s, "b", rnd),
            newVar(s, "c", rnd),
            new IntVar(s, "length", 1, 4),
            new IntVar(s, "use", 1, 3)
          };
          int[] d = {0, 1 + rnd.nextInt(3), 1 + rnd.nextInt(3)};
          int[] r = {1 + rnd.nextInt(3), 0, 1 + rnd.nextInt(3)};
          IntVar[] durations = {v[3], new IntVar(s, d[1], d[1]), new IntVar(s, d[2], d[2])};
          IntVar[] resources = {new IntVar(s, r[0], r[0]), v[4], new IntVar(s, r[2], r[2])};
          Predicate<int[]> fits =
              t -> {
                for (int time = -10; time < 12; time++) {
                  int load = 0;
                  for (int k = 0; k < 3; k++) {
                    int length = k == 0 ? t[3] : d[k];
                    if (t[k] <= time && time < t[k] + length) {
                      load += k == 1 ? t[4] : r[k];
                    }
                  }
                  if (load > 3) {
                    return false;
                  }
                }
                return true;
              };
          return new Model(
              new Cumulative(Arrays.copyOf(v, 3), durations, resources, new IntVar(s, 3, 3)),
              fits,
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd),
            newVar(s, "b", rnd),
            newVar(s, "c", rnd),
            new BooleanVar(s, "p"),
            new BooleanVar(s, "q"),
            new BooleanVar(s, "r")
          };
          int[] d = {2 + rnd.nextInt(3), 2 + rnd.nextInt(3), 2 + rnd.nextInt(3)};
          IntVar[] durations = new IntVar[3];
          IntVar[] resources = new IntVar[3];
          for (int k = 0; k < 3; k++) {
            durations[k] = new IntVar(s, d[k], d[k]);
            resources[k] = new IntVar(s, 1, 1);
          }
          Predicate<int[]> fits =
              t -> {
                for (int time = -10; time < 12; time++) {
                  int load = 0;
                  for (int k = 0; k < 3; k++) {
                    if (t[3 + k] == 1 && t[k] <= time && time < t[k] + d[k]) {
                      load++;
                    }
                  }
                  if (load > 1) {
                    return false;
                  }
                }
                return true;
              };
          return new Model(
              new CumulativeOptional(
                  Arrays.copyOf(v, 3),
                  durations,
                  resources,
                  new IntVar(s, 1, 1),
                  Arrays.copyOfRange(v, 3, 6)),
              fits,
              v);
        });
    // alternative over two optional intervals: p0, s0, d0, then p, s, d of each
    m.add(
        s -> {
          IntVar[] v = {
            new IntVar(s, "p0", 0, 1),
            new IntVar(s, "s0", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d0", rnd.nextInt(2), 1 + rnd.nextInt(2)),
            new IntVar(s, "p1", 0, 1),
            new IntVar(s, "s1", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d1", rnd.nextInt(2), 1 + rnd.nextInt(2)),
            new IntVar(s, "p2", 0, 1),
            new IntVar(s, "s2", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d2", rnd.nextInt(2), 1 + rnd.nextInt(2))
          };
          Predicate<int[]> alternative =
              t -> {
                int present = -1;
                for (int k = 3; k < 9; k += 3) {
                  if (t[k] == 1) {
                    if (present >= 0) {
                      return false;
                    }
                    present = k;
                  }
                }
                if (present < 0) {
                  return t[0] == 0 && t[2] == 0;
                }
                return t[0] == 1 && t[1] == t[present + 1] && t[2] == t[present + 2];
              };
          return new Model(
              new Alternative(
                  v[0],
                  v[1],
                  v[2],
                  new IntVar[] {v[3], v[6]},
                  new IntVar[] {v[4], v[7]},
                  new IntVar[] {v[5], v[8]}),
              alternative,
              v);
        });
    // span over two optional intervals: p0, s0, d0, then p, s, d of each
    m.add(
        s -> {
          IntVar[] v = {
            new IntVar(s, "p0", 0, 1),
            new IntVar(s, "s0", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d0", rnd.nextInt(2), 1 + rnd.nextInt(2)),
            new IntVar(s, "p1", 0, 1),
            new IntVar(s, "s1", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d1", rnd.nextInt(2), 1 + rnd.nextInt(2)),
            new IntVar(s, "p2", 0, 1),
            new IntVar(s, "s2", rnd.nextInt(2), 2 + rnd.nextInt(2)),
            new IntVar(s, "d2", rnd.nextInt(2), 1 + rnd.nextInt(2))
          };
          Predicate<int[]> span =
              t -> {
                boolean any = false;
                int start = Integer.MAX_VALUE;
                int end = Integer.MIN_VALUE;
                for (int k = 3; k < 9; k += 3) {
                  if (t[k] == 1) {
                    any = true;
                    start = Math.min(start, t[k + 1]);
                    end = Math.max(end, t[k + 1] + t[k + 2]);
                  }
                }
                if (!any) {
                  return t[0] == 0 && t[2] == 0;
                }
                return t[0] == 1 && t[1] == start && t[1] + t[2] == end;
              };
          return new Model(
              new Span(
                  v[0],
                  v[1],
                  v[2],
                  new IntVar[] {v[3], v[6]},
                  new IntVar[] {v[4], v[7]},
                  new IntVar[] {v[5], v[8]}),
              span,
              v);
        });
    // a unary resource whose uses 0 or 1 are the presences of optional tasks: a task that fits in
    // no gap of the others' compulsory parts gets use 0
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd),
            newVar(s, "b", rnd),
            newVar(s, "c", rnd),
            newVar(s, "e", rnd),
            new IntVar(s, "p", 0, 1),
            new IntVar(s, "q", 0, 1),
            new IntVar(s, "r", 0, 1)
          };
          int[] d = {
            1 + rnd.nextInt(3), 1 + rnd.nextInt(3), 1 + rnd.nextInt(3), 1 + rnd.nextInt(3)
          };
          IntVar[] durations = new IntVar[4];
          IntVar[] resources = {v[4], v[5], v[6], new IntVar(s, 1, 1)};
          for (int k = 0; k < 4; k++) {
            durations[k] = new IntVar(s, d[k], d[k]);
          }
          Predicate<int[]> fits =
              t -> fitsUnder(Arrays.copyOf(t, 4), d, new int[] {t[4], t[5], t[6], 1}, 1);
          return new Model(
              new CumulativeUnary(
                  Arrays.copyOf(v, 4), durations, resources, new IntVar(s, 1, 1), true, true),
              fits,
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd),
            newVar(s, "b", rnd),
            newVar(s, "c", rnd),
            newVar(s, "d", rnd),
            new IntVar(s, "n", 1, 4)
          };
          return new Model(
              new Values(Arrays.copyOf(v, 4), v[4]),
              t -> Arrays.stream(t, 0, 4).distinct().count() == t[4],
              v);
        });
    m.add(
        s -> {
          IntVar[] v = {
            newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd), newVar(s, "d", rnd)
          };
          int counter = 1 + rnd.nextInt(2);
          int value = rnd.nextInt(3) - 1;
          return rnd.nextBoolean()
              ? new Model(
                  new AtMost(v, counter, value),
                  t -> Arrays.stream(t).filter(w -> w == value).count() <= counter,
                  v)
              : new Model(
                  new AtLeast(v, counter + 1, value),
                  t -> Arrays.stream(t).filter(w -> w == value).count() > counter,
                  v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "c", rnd)};
          return new Model(new AllEqual(v), t -> t[0] == t[1] && t[1] == t[2], v);
        });
    m.add(
        s -> {
          IntVar[] v = {newVar(s, "a", rnd), newVar(s, "b", rnd), newVar(s, "e", rnd)};
          IntVar[] list =
              rnd.nextBoolean() ? new IntVar[] {v[0], v[1]} : new IntVar[] {v[0], v[1], v[0]};
          return new Model(new Member(list, v[2]), t -> t[2] == t[0] || t[2] == t[1], v);
        });
    return m;
  }

  private static boolean distinct(int[] t) {
    for (int i = 0; i < t.length; i++) {
      for (int j = i + 1; j < t.length; j++) {
        if (t[i] == t[j]) {
          return false;
        }
      }
    }
    return true;
  }

  // x^y as MiniZinc's int_pow: 1 div x^-y for y < 0, none for x = 0 then
  private static boolean pow(int[] t) {
    if (t[1] < 0) {
      return t[0] != 0 && t[2] == (t[0] == 1 ? 1 : t[0] == -1 ? ((t[1] & 1) == 0 ? 1 : -1) : 0);
    }
    long p = 1;
    for (int i = 0; i < t[1]; i++) {
      p *= t[0];
    }
    return p == t[2];
  }

  /**
   * The entry marks are one array per trail, shared by the table explanations: each new mark covers
   * the position asked for and differs from every earlier mark, so stale flags of another
   * explanation never count.
   */
  @Test
  void detachedTrailIsNotKeptByTheBooleanVariablesItNumbered() {
    // every Boolean variable pointed to the trail that numbered it, and the trail to the LCG solver
    // through its callbacks: after LCG gave way to free search without learning, the whole solver
    // stayed live (rcpsp-wet-diverse j90_48_4 under -f, 2.35 million variables)
    Store store = new Store();
    BooleanVar a = new BooleanVar(store, "a");
    BooleanVar b = new BooleanVar(store, "b");
    AtomicTrail trail = new AtomicTrail(store);
    int idA = trail.id(a);
    int idB = trail.id(b);
    assertThat(a.trailOwner).isSameAs(trail);
    trail.detach();
    assertThat(a.trailOwner).isNull();
    assertThat(b.trailOwner).isNull();
    // a detached trail still knows its variables by the same numbers
    assertThat(trail.id(b)).isEqualTo(idB);
    assertThat(trail.id(a)).isEqualTo(idA);
    // another trail's numbering stays
    AtomicTrail other = new AtomicTrail(store);
    other.id(a);
    trail.detach();
    assertThat(a.trailOwner).isSameAs(other);
  }

  @Test
  void booleanVariablesAreNumberedWithoutABoxedMap() throws ReflectiveOperationException {
    // the trail kept an identity map from every Boolean variable to a boxed number, though each
    // variable keeps its number itself: 11 MB of the 413 MB of MiniZinc Challenge 2010 rcpsp_max
    // psp_ubo500_33 during LCG search
    Store store = new Store();
    BooleanVar[] b = new BooleanVar[100];
    for (int i = 0; i < b.length; i++) {
      b[i] = new BooleanVar(store, "b" + i);
    }
    AtomicTrail trail = new AtomicTrail(store);
    int[] ids = new int[b.length];
    for (int i = 0; i < b.length; i++) {
      ids[i] = trail.id(b[i]);
    }
    java.lang.reflect.Field map = AtomicTrail.class.getDeclaredField("booleanIds");
    map.setAccessible(true);
    assertThat((java.util.Map<?, ?>) map.get(trail)).isEmpty();
    assertThat(Arrays.stream(ids).distinct().count()).isEqualTo(b.length);
    // a second trail takes some variables over; both keep their numbers when they alternate
    AtomicTrail other = new AtomicTrail(store);
    int[] otherIds = new int[b.length];
    for (int i = 0; i < b.length; i += 2) {
      otherIds[i] = other.id(b[i]);
    }
    for (int round = 0; round < 3; round++) {
      for (int i = 0; i < b.length; i++) {
        assertThat(trail.id(b[i])).isEqualTo(ids[i]);
      }
      for (int i = 0; i < b.length; i += 2) {
        assertThat(other.id(b[i])).isEqualTo(otherIds[i]);
      }
    }
    // a variable first numbered by the second trail gets a new number there, not a taken one
    int fresh = other.id(b[1]);
    for (int i = 0; i < b.length; i += 2) {
      assertThat(fresh).isNotEqualTo(otherIds[i]);
    }
    assertThat(trail.id(b[1])).isEqualTo(ids[1]);
  }

  @Test
  void entryMarksAreFreshForEveryCallAndCoverThePosition() {
    AtomicTrail trail = new AtomicTrail(new Store());
    int first = trail.newEntryMark(10);
    int[] marks = trail.entryMarks();
    assertThat(marks).hasSizeGreaterThanOrEqualTo(10);
    marks[3] = first;
    int second = trail.newEntryMark(5);
    assertThat(second).isNotEqualTo(first);
    assertThat(trail.entryMarks()).isSameAs(marks);
    assertThat(trail.entryMarks()[3]).isNotEqualTo(second);
    int third = trail.newEntryMark(5000);
    assertThat(trail.entryMarks()).hasSizeGreaterThanOrEqualTo(5000);
    assertThat(trail.entryMarks()[3]).isEqualTo(first).isNotEqualTo(third);
    trail.detach();
  }

  /**
   * A start pushed past a compulsory part across a range whose values are all out already: the
   * reason is the compulsory part, not one removal per value (carpet-cutting had cumulative reasons
   * of 300 to 600 atoms this way).
   */
  @Test
  void rootDomainOfAVariableFirstChangedAboveTheRootIsItsDomainThere() {
    // a variable created after the trail and first changed at level 1 took the domain of level 1
    // as its root: the objective of a --proof run, fixed while tabu search checked a solution,
    // was a constant in the OPB model (MiniZinc fuzz seed 2022446)
    Store store = new Store();
    new IntVar(store, "a", 0, 1);
    AtomicTrail trail = new AtomicTrail(store);
    IntVar late = new IntVar(store, "late", -2, 0);
    store.setLevel(1);
    late.domain.in(store.level, late, -2, -2);
    assertThat(trail.rootDomain(late).min()).isEqualTo(-2);
    assertThat(trail.rootDomain(late).max()).isZero();
    store.removeLevel(1);
    store.setLevel(0);
    assertThat(late.max()).isZero();
    assertThat(trail.rootDomain(late).max()).isZero();
  }

  @Test
  void rootDomainOfAVariableCreatedLaterGrowsTheArrays() {
    // root[slot(x)] read the array before slot(x) grew it: an index out of bounds
    Store store = new Store();
    new IntVar(store, "a", 0, 1);
    AtomicTrail trail = new AtomicTrail(store);
    IntVar late = null;
    for (int i = 0; i < 20; i++) {
      late = new IntVar(store, "v" + i, i, i + 3);
    }
    assertThat(trail.rootDomain(late).max()).isEqualTo(22);
    assertThat(trail.lateVariables()).isEqualTo(1);
  }

  @Test
  void cumulativeStartAcrossRemovedValuesCitesTheCompulsoryPart() {
    Store store = new Store();
    IntVar s = new IntVar(store, "s", 0, 300);
    IntVar b = new IntVar(store, "b", 50, 60);
    IntVar one = new IntVar(store, 1, 1);
    IntVar[] durations = {new IntVar(store, 10, 10), new IntVar(store, 60, 60)};
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new Cumulative(new IntVar[] {s, b}, durations, new IntVar[] {one, one}, one));
    store.setLevel(store.level + 1);
    s.domain.inMin(store.level, s, 51);
    for (int v = 52; v <= 105; v++) {
      s.domain.inComplement(store.level, s, v);
    }
    assertThat(store.consistency()).isTrue();
    assertThat(s.min()).isEqualTo(110);
    int entry = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == s && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 110) {
        entry = e;
      }
    }
    assertThat(entry).isNotNegative();
    EntryList reason = new EntryList();
    trail.explain(entry, reason);
    reason.sortUnique(0);
    assertThat(reason.size()).isLessThanOrEqualTo(2);
    trail.detach();
  }

  @Test
  void atomsRebuildDomainsAndReasonsAreSound() {
    Random rnd = new Random(7);
    int checked = 0;
    for (int instance = 0; instance < 300; instance++) {
      for (Function<Store, Model> generator : models(rnd)) {
        checked += dive(generator, rnd);
      }
    }
    assertThat(checked).isGreaterThan(1000);
  }

  /**
   * Products over domains too wide to enumerate supports: their reasons come from the bounds and
   * must still imply the propagated atoms.
   */
  @Test
  void wideProductReasonsAreSound() {
    Random rnd = new Random(13);
    int checked = 0;
    for (int instance = 0; instance < 40; instance++) {
      int lo = -rnd.nextInt(2) * 150;
      checked +=
          dive(
              s -> {
                IntVar[] v = {
                  new IntVar(s, "x", lo, lo + 150),
                  new IntVar(s, "b", 0, 1),
                  new IntVar(s, "z", -160, 160)
                };
                return new Model(new XmulYeqZ(v[0], v[1], v[2]), t -> t[0] * t[1] == t[2], v);
              },
              rnd);
      checked +=
          dive(
              s -> {
                IntVar[] v = {new IntVar(s, "x", -150, 150), new IntVar(s, "z", 0, 400)};
                return new Model(new XmulYeqZ(v[0], v[0], v[1]), t -> t[0] * t[0] == t[1], v);
              },
              rnd);
    }
    assertThat(checked).isGreaterThan(100);
  }

  /**
   * Products with one factor wider than the supports enumerated for it (wordpress): the narrower
   * factor or z is enumerated instead, and the reasons must still imply the propagated atoms.
   */
  @Test
  void productsEnumerateTheNarrowerRange() {
    Random rnd = new Random(17);
    int checked = 0;
    for (int instance = 0; instance < 8; instance++) {
      checked +=
          dive(
              s -> {
                IntVar[] v = {
                  holey(s, "x", 1, 1100, rnd),
                  new IntVar(s, "y", -2, 2),
                  new IntVar(s, "z", -30, 30)
                };
                return new Model(new XmulYeqZ(v[0], v[1], v[2]), t -> t[0] * t[1] == t[2], v);
              },
              rnd);
      checked +=
          dive(
              s -> {
                IntVar[] v = {
                  new IntVar(s, "b", 0, 1), holey(s, "x", 1, 1100, rnd), new IntVar(s, "z", 0, 60)
                };
                return new Model(new XmulYeqZ(v[0], v[1], v[2]), t -> t[0] * t[1] == t[2], v);
              },
              rnd);
    }
    assertThat(checked).isGreaterThan(50);
  }

  private static IntVar holey(Store s, String name, int lo, int hi, Random rnd) {
    IntVar x = new IntVar(s, name, lo, hi);
    for (int k = 0; k < 60; k++) {
      int v = lo + 1 + rnd.nextInt(Math.min(80, hi - lo - 1));
      x.domain.subtractAdapt(v);
    }
    x.refreshBounds();
    return x;
  }

  /**
   * x * y = z over non-negative ranges (MZNC 2018 train: load times arrival): z >= 1530, then x >=
   * 75 and y >= 54 raise z to 4050. The bounds of x and y exclude every value of z below 4050, so
   * the reason is those two bounds; z's own earlier bound would only weaken the learnt clause.
   */
  @Test
  void productBoundReasonLeavesOutTheOwnEarlierBound() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 500);
    IntVar y = new IntVar(store, "y", 0, 1140);
    IntVar z = new IntVar(store, "z", 0, 570000);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new XmulYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    z.domain.inMin(store.level, z, 1530);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, 75);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    y.domain.inMin(store.level, y, 54);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(4050);
    int raised = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 4050) {
        raised = e;
      }
    }
    assertThat(raised).isNotNegative();
    EntryList reason = new EntryList();
    assertThat(trail.explain(raised, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(2);
    for (int k = 0; k < reason.size(); k++) {
      int e = reason.get(k);
      assertThat(trail.variable(e)).isNotSameAs(z);
      assertThat(trail.kind(e)).isEqualTo(AtomicTrail.GE);
      assertThat(trail.value(e)).isEqualTo(trail.variable(e) == x ? 75 : 54);
    }
    trail.detach();
  }

  /**
   * x + y = z with x fixed to 5 by two bounds, then y >= 10 raises z to 15: the bounds reason is x
   * >= 5 and y >= 10, without x <= 5, which the shift of the fixed term would cite.
   */
  @Test
  void sumBoundReasonCitesOneBoundOfAFixedTerm() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 20);
    IntVar y = new IntVar(store, "y", 0, 20);
    IntVar z = new IntVar(store, "z", 0, 40);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new XplusYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, 5);
    x.domain.inMax(store.level, x, 5);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    y.domain.inMin(store.level, y, 10);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(15);
    int raised = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 15) {
        raised = e;
      }
    }
    assertThat(raised).isNotNegative();
    EntryList reason = new EntryList();
    assertThat(trail.explain(raised, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(2);
    for (int k = 0; k < reason.size(); k++) {
      assertThat(trail.kind(reason.get(k))).isEqualTo(AtomicTrail.GE);
    }
    trail.detach();
  }

  /**
   * x * b = z with x in 1..5000 (wordpress): b >= 1, then x != 100 removes 100 from z. Supports of
   * z = 100 are enumerated over b, the narrower factor, so the reason is b >= 1 and x != 100, not
   * the generic one (x is wider than the supports enumerated for it).
   */
  @Test
  void productWithAWideFactorHasItsOwnReason() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 5000);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 5000);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new XmulYeqZ(x, b, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    b.domain.inMin(store.level, b, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x.domain.inComplement(store.level, x, 100);
    assertThat(store.consistency()).isTrue();
    assertThat(z.domain.contains(100)).isFalse();
    int removal = -1;
    int hole = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.NE && trail.value(e) == 100) {
        removal = e;
      }
      if (trail.variable(e) == x && trail.kind(e) == AtomicTrail.NE && trail.value(e) == 100) {
        hole = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(removal, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by XmulYeqZ, not by its replay").isFalse();
    boolean citesHole = false;
    for (int k = 0; k < reason.size(); k++) {
      citesHole |= reason.get(k) == hole;
      assertThat(trail.variable(reason.get(k))).isNotSameAs(z);
    }
    assertThat(citesHole).isTrue();
    trail.detach();
  }

  /**
   * [a0, a1] lex<= [b0, b1] with a1 in 0..20000 (wordpress: prices in the symmetry-breaking chain):
   * a0 >= 2 propagates b0 >= 2, explained by the chain from the domains on the trail. Before, a
   * vector with more than 10,000 root values made every reason generic.
   */
  @Test
  void lexChainWithAWideVariableHasItsOwnReason() {
    Store store = new Store();
    IntVar a0 = new IntVar(store, "a0", 0, 3);
    IntVar a1 = new IntVar(store, "a1", 0, 20000);
    IntVar b0 = new IntVar(store, "b0", 0, 3);
    IntVar b1 = new IntVar(store, "b1", 0, 3);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(new IntVar[][] {{a0, a1}, {b0, b1}}, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a0.domain.inMin(store.level, a0, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(b0.min()).isEqualTo(2);
    int bound = -1;
    int decision = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == b0 && trail.kind(e) == AtomicTrail.GE) {
        bound = e;
      }
      if (trail.variable(e) == a0 && trail.kind(e) == AtomicTrail.GE) {
        decision = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(bound, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(reason.get(0)).isEqualTo(decision);
    trail.detach();
  }

  /**
   * [a0, a1, a2] lex<= [b0, b1, b2]: a0 >= 2 propagates b0 >= 2 whatever a1 and a2 are, so its
   * reason is the a0 bound alone. Before, a reason cited every atom of the vectors up to the pruned
   * one (wordpress: 11,000 atoms per reason).
   */
  @Test
  void lexChainReasonCitesOnlyTheNeededPrefix() {
    Store store = new Store();
    IntVar[] a = {
      new IntVar(store, "a0", 0, 3), new IntVar(store, "a1", 0, 3), new IntVar(store, "a2", 0, 3)
    };
    IntVar[] b = {
      new IntVar(store, "b0", 0, 3), new IntVar(store, "b1", 0, 3), new IntVar(store, "b2", 0, 3)
    };
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(new IntVar[][] {a, b}, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a[1].domain.inMax(store.level, a[1], 2);
    a[2].domain.inMin(store.level, a[2], 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a[0].domain.inMin(store.level, a[0], 2);
    assertThat(store.consistency()).isTrue();
    assertThat(b[0].min()).isEqualTo(2);
    int bound = -1;
    int decision = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == b[0] && trail.kind(e) == AtomicTrail.GE) {
        bound = e;
      }
      if (trail.variable(e) == a[0] && trail.kind(e) == AtomicTrail.GE) {
        decision = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(bound, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
    reason.sortUnique(0);
    assertThat(reason.size()).isEqualTo(1);
    assertThat(reason.get(0)).isEqualTo(decision);
    trail.detach();
  }

  /**
   * lex_chain over a, b, c, d (Cutstock): a0 >= 1 moves the whole chain up, then c0 >= 2 gives d0
   * >= 2. The reason of d0 >= 2 cites only c; the vectors before it are not read or cited.
   */
  @Test
  void lexChainReasonReadsOnlyNearbyVectors() {
    Store store = new Store();
    IntVar[][] x = new IntVar[4][2];
    for (int i = 0; i < 4; i++) {
      for (int k = 0; k < 2; k++) {
        x[i][k] = new IntVar(store, "x" + i + "_" + k, 0, 3);
      }
    }
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(x, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[0][0].domain.inMin(store.level, x[0][0], 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[2][0].domain.inMin(store.level, x[2][0], 2);
    assertThat(store.consistency()).isTrue();
    assertThat(x[3][0].min()).isEqualTo(2);
    int bound = -1;
    int decision = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == x[3][0] && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 2) {
        bound = e;
      }
      if (trail.variable(e) == x[2][0] && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 2) {
        decision = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(bound, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
    reason.sortUnique(0);
    boolean cited = false;
    for (int r = 0; r < reason.size(); r++) {
      IntVar v = trail.variable(reason.get(r));
      assertThat(v).as("x0 and x1 are not cited").isNotIn((Object[]) x[0]).isNotIn((Object[]) x[1]);
      cited |= reason.get(r) == decision;
    }
    assertThat(cited).isTrue();
    trail.detach();
  }

  /**
   * lex_chain over [one, a] and [one, b], where one is the same fixed variable in both vectors (the
   * flattener shares one variable per constant; SocialGolfers fixes the first week this way): a >=
   * 2 gives b >= 2, explained by LexChain. Before, the repeated constant counted as a repeated
   * variable and every reason was generic (373 atoms on SocialGolfers-08-04-10).
   */
  @Test
  void lexChainWithARepeatedConstantHasItsOwnReason() {
    Store store = new Store();
    IntVar one = new IntVar(store, "one", 1, 1);
    IntVar a = new IntVar(store, "a", 0, 3);
    IntVar b = new IntVar(store, "b", 0, 3);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(new IntVar[][] {{one, a}, {one, b}}, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.inMin(store.level, a, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(b.min()).isEqualTo(2);
    int bound = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == b && trail.kind(e) == AtomicTrail.GE) {
        bound = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(bound, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(trail.variable(reason.get(0))).isEqualTo(a);
    trail.detach();
  }

  /**
   * lex_chain over x0 = [1, 3], x1, x2 = [2, 0] (SocialGolfers): x1 is between them, so x1[1] loses
   * 1 and 2, which neither side rules out alone ([2, 1] is above x0, [1, 1] below x2). The removals
   * get their own reason from both neighbours instead of the generic one.
   */
  @Test
  void lexChainPruningByBothSidesHasItsOwnReason() {
    Store store = new Store();
    IntVar[][] x = new IntVar[3][2];
    for (int i = 0; i < 3; i++) {
      for (int k = 0; k < 2; k++) {
        x[i][k] = new IntVar(store, "x" + i + "_" + k, 0, 3);
      }
    }
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(x, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[0][0].domain.in(store.level, x[0][0], 1, 1);
    x[0][1].domain.in(store.level, x[0][1], 3, 3);
    x[2][0].domain.in(store.level, x[2][0], 2, 2);
    x[2][1].domain.in(store.level, x[2][1], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x[1][1].domain.contains(1)).isFalse();
    assertThat(x[1][1].domain.contains(2)).isFalse();
    int removal = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == x[1][1]
          && trail.removedMin(e) <= 1
          && trail.removedMax(e) >= 1
          && trail.kind(e) == AtomicTrail.NE) {
        removal = e;
      }
    }
    assertThat(removal).isNotNegative();
    EntryList reason = new EntryList();
    assertThat(trail.explain(removal, reason)).isTrue();
    assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
    reason.sortUnique(0);
    for (int r = 0; r < reason.size(); r++) {
      assertThat(trail.variable(reason.get(r))).isNotEqualTo(x[1][1]);
    }
    trail.detach();
  }

  /**
   * lex_chain over six 0..1 vectors (Cutstock): x5[0] <= 0 moves every x[k][0] down to 0. LexChain
   * prunes them from x4 down to x0, so the reason of each x[k][0] <= 0 is the same atom of x[k + 1]
   * and no reason reads the whole chain.
   */
  @Test
  void lexChainPrunesTowardsTheChainItFollows() {
    Store store = new Store();
    int m = 6;
    IntVar[][] x = new IntVar[m][2];
    for (int i = 0; i < m; i++) {
      for (int k = 0; k < 2; k++) {
        x[i][k] = new IntVar(store, "x" + i + "_" + k, 0, 1);
      }
    }
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LexChain(x, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[m - 1][0].domain.inMax(store.level, x[m - 1][0], 0);
    assertThat(store.consistency()).isTrue();
    int[] atom = new int[m];
    for (int e = 0; e < trail.size(); e++) {
      for (int i = 0; i < m; i++) {
        if (trail.variable(e) == x[i][0] && trail.kind(e) == AtomicTrail.LE) {
          atom[i] = e;
        }
      }
    }
    for (int i = 0; i < m - 1; i++) {
      assertThat(x[i][0].max()).isZero();
      EntryList reason = new EntryList();
      assertThat(trail.explain(atom[i], reason)).isTrue();
      assertThat(trail.replayed()).as("explained by LexChain, not by its replay").isFalse();
      reason.sortUnique(0);
      assertThat(reason.size()).as("reason of x%d_0 <= 0", i).isEqualTo(1);
      assertThat(reason.get(0)).as("reason of x%d_0 <= 0", i).isEqualTo(atom[i + 1]);
    }
    trail.detach();
  }

  /**
   * all_equal(a, b, c) (generalized-peacable-queens): a != 2 removes 2 from b and c, and b >= 3
   * moves a and c to 3. Each atom is explained by the same atom of one other variable instead of
   * the generic reason that cites the domains of all three.
   */
  @Test
  void allEqualHasItsOwnReasons() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 5);
    IntVar b = new IntVar(store, "b", 0, 5);
    IntVar c = new IntVar(store, "c", 0, 5);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new AllEqual(new IntVar[] {a, b, c}));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.inComplement(store.level, a, 2);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    b.domain.inMin(store.level, b, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(c.min()).isEqualTo(3);
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == null || trail.variable(e) == a && trail.kind(e) == AtomicTrail.NE) {
        continue;
      }
      if (trail.variable(e) == b && trail.kind(e) == AtomicTrail.GE) {
        continue;
      }
      EntryList reason = new EntryList();
      assertThat(trail.explain(e, reason)).isTrue();
      assertThat(trail.replayed()).as("explained by AllEqual, not by its replay").isFalse();
      reason.sortUnique(0);
      assertThat(reason.size()).as("reason of %s", trail.atomString(e)).isEqualTo(1);
      assertThat(trail.kind(reason.get(0))).isEqualTo(trail.kind(e));
      assertThat(trail.value(reason.get(0))).isEqualTo(trail.value(e));
    }
    trail.detach();
  }

  /**
   * The dynamic program of Knapsack removes the capacities no item choice reaches. While LCG
   * records the changes each would be a {@code !=} atom whose only reason is every item (mknap2-1:
   * 13,000 generic reasons of 178 atoms), so the capacity then keeps only its bounds.
   */
  @Test
  void knapsackCapacityKeepsItsBoundsWhileRecorded() {
    int[] profits = {1, 1};
    int[] weights = {3, 5};
    Store plain = new Store();
    IntVar[] q = {new IntVar(plain, "a", 0, 1), new IntVar(plain, "b", 0, 1)};
    IntVar capacity = new IntVar(plain, "capacity", 0, 8);
    plain.impose(
        new KnapsackDP(profits, weights, q, capacity, new IntVar(plain, "profit", 0, 2))
            .adaptive(false));
    assertThat(plain.consistency()).isTrue();
    assertThat(capacity.getSize()).as("holes without a trail").isEqualTo(4);

    Store store = new Store();
    IntVar[] r = {new IntVar(store, "a", 0, 1), new IntVar(store, "b", 0, 1)};
    IntVar recorded = new IntVar(store, "capacity", 0, 8);
    IntVar profit = new IntVar(store, "profit", 0, 2);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new KnapsackDP(profits, weights, r, recorded, profit).adaptive(false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    r[0].domain.in(store.level, r[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(recorded.min()).isEqualTo(3);
    for (int entry = 0; entry < trail.size(); entry++) {
      assertThat(trail.variable(entry) == recorded && trail.kind(entry) == AtomicTrail.NE)
          .as("hole %s", trail.atomString(entry))
          .isFalse();
    }
    trail.detach();
  }

  /**
   * Member([a, b, c], e): c's bounds and holes bound e, and once a and b are apart from e, c is the
   * last candidate and takes e's bounds. Each reason is one decision, not the generic one, except c
   * &gt;= 4: it cites the earliest entry that removes each value of e below 4, e != 3 and e &gt;=
   * 4.
   */
  @Test
  void memberHasItsOwnReasons() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 2);
    IntVar b = new IntVar(store, "b", 0, 2);
    IntVar c = new IntVar(store, "c", 0, 9);
    IntVar e = new IntVar(store, "e", 0, 9);
    AtomicTrail trail = new AtomicTrail(store);
    Member member = new Member(new IntVar[] {a, b, c}, e);
    store.impose(member);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    c.domain.inMax(store.level, c, 5);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    c.domain.inComplement(store.level, c, 3);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    e.domain.inMin(store.level, e, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(e.max()).isEqualTo(5);
    assertThat(e.domain.contains(3)).isFalse();
    assertThat(c.min()).isEqualTo(4);
    int explained = 0;
    for (int entry = 0; entry < trail.size(); entry++) {
      if (trail.reason(entry) != member) {
        continue;
      }
      EntryList reason = new EntryList();
      assertThat(trail.explain(entry, reason)).isTrue();
      assertThat(trail.replayed()).as("explained by Member, not by its replay").isFalse();
      reason.sortUnique(0);
      assertThat(reason.size())
          .as("reason of %s", trail.atomString(entry))
          .isEqualTo("[c >= 4]".equals(trail.atomString(entry)) ? 2 : 1);
      explained++;
    }
    assertThat(explained).isGreaterThanOrEqualTo(3);
    trail.detach();
  }

  /**
   * y = |x| with x in -1,000,000..1,000,000: y >= 500,000 leaves x its bounds while a trail
   * records, instead of a gap of 999,999 values that would each be a {@code !=} atom (city-position
   * learnt clauses of thousands of literals). x moves past the gap once a bound falls in it.
   */
  @Test
  void absoluteValueGapIsNotRecordedValueByValue() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1_000_000, 1_000_000);
    IntVar y = new IntVar(store, "y", 0, 1_000_000);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new AbsXeqY(x, y));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    y.domain.inMin(store.level, y, 500_000);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x.getSize()).isEqualTo(2_000_001);
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, -10);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(500_000);
    trail.detach();
  }

  /**
   * x + y = z with x fixed: without a trail y takes the holes of z shifted, while a trail records
   * it keeps to the bounds, since each copied hole would be a {@code !=} atom of its own (celar
   * frequency differences made 280k SAT variables in 30 s). The solutions stay the same: y = 2
   * fails once y is fixed.
   */
  @Test
  void sumWithFixedTermKeepsToBoundsWhileRecording() {
    for (boolean recording : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 3, 3);
      IntVar y = new IntVar(store, "y", 0, 20);
      IntVar z = new IntVar(store, "z", 0, 20);
      for (int v = 1; v <= 19; v += 2) {
        z.domain.inComplement(store.level, z, v);
      }
      AtomicTrail trail = recording ? new AtomicTrail(store) : null;
      store.impose(new XplusYeqZ(x, y, z));
      assertThat(store.consistency()).isTrue();
      assertThat(y.min()).isEqualTo(1);
      assertThat(y.max()).isEqualTo(17);
      assertThat(y.getSize()).isEqualTo(recording ? 17 : 9);
      assertThat(y.domain.contains(2)).isEqualTo(recording);
      if (trail != null) {
        store.setLevel(store.level + 1);
        y.domain.in(store.level, y, 2, 2);
        assertThat(store.consistency()).isFalse();
        trail.detach();
      }
    }
  }

  /**
   * x + 19 y - z = 19 (or_matching_orig): z has lost 19..84, and x != 9 with y >= 5 leaves 1..18
   * and 85 without a support, so domain consistency moves z from 1 to 86. The reason of z >= 86
   * must hold the holes 81..84, which have supports in the domains of x and y; it held only the
   * holes next to the bound, and admitted z = 81 (a wrong optimum under --lcg).
   */
  @Test
  void linearIntDomBoundReasonHoldsEveryHoleItSkips() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 19);
    IntVar y = new IntVar(store, "y", 1, 19);
    IntVar z = new IntVar(store, "z", 1, 361);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new LinearIntDom(new IntVar[] {x, y, z}, new int[] {1, 19, -1}, "==", 19));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    z.domain.in(store.level, z, new IntervalDomain(1, 361).subtract(19, 84));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x.domain.inComplement(store.level, x, 9);
    y.domain.inMin(store.level, y, 5);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(86);
    int zBound = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 86) {
        zBound = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(zBound, reason)).isTrue();
    for (int u = 81; u <= 84; u++) {
      boolean excluded = false;
      for (int k = 0; k < reason.size(); k++) {
        int f = reason.get(k);
        if (trail.variable(f) == z
            && (trail.kind(f) == AtomicTrail.NE && trail.value(f) == u
                || trail.kind(f) == AtomicTrail.GE && trail.value(f) > u
                || trail.kind(f) == AtomicTrail.LE && trail.value(f) < u)) {
          excluded = true;
        }
      }
      assertThat(excluded)
          .as("z = %d (x = %d, y = 5) is excluded by the reason", u, u - 76)
          .isTrue();
    }
    trail.detach();
  }

  /**
   * x * b = z with x in 1..1000 and b in 0..1: z >= 500 propagates x >= 500, which removes more
   * values than supports are enumerated for. Its reason is z >= 500, not the generic one.
   */
  @Test
  void wideProductBoundHasItsOwnReason() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 1000);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 1000);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new XmulYeqZ(x, b, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    z.domain.inMin(store.level, z, 500);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(500);
    int xBound = -1;
    int zBound = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == x && trail.kind(e) == AtomicTrail.GE) {
        xBound = e;
      }
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 500) {
        zBound = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(xBound, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(reason.get(0)).isEqualTo(zBound);
    trail.detach();
  }

  /**
   * x * x = z with x in 0..1566 (gbac): z <= 10000 propagates x <= 100, explained by z <= 10000.
   */
  @Test
  void wideSquareBoundHasItsOwnReason() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1566);
    IntVar z = new IntVar(store, "z", 0, 1566 * 1566);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new XmulYeqZ(x, x, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    z.domain.inMax(store.level, z, 10000);
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isEqualTo(100);
    int xBound = -1;
    int zBound = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == x && trail.kind(e) == AtomicTrail.LE) {
        xBound = e;
      }
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.LE && trail.value(e) == 10000) {
        zBound = e;
      }
    }
    EntryList reason = new EntryList();
    assertThat(trail.explain(xBound, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(reason.get(0)).isEqualTo(zBound);
    trail.detach();
  }

  /**
   * x + y + 2z <= 10 with x >= 1, then x >= 2, then y >= 4 propagating z <= 2: the bound z <= 2
   * needs x + y >= 5 only, so its reason cites x >= 1, the earlier and weaker entry of x.
   */
  @Test
  void linearReasonCitesTheEarliestBoundTheSlackAllows() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    IntVar z = new IntVar(store, "z", 0, 5);
    AtomicTrail trail = new AtomicTrail(store);
    LinearInt sum = new LinearInt(new IntVar[] {x, y, z}, new int[] {1, 1, 2}, "<=", 10);
    store.impose(sum);
    assertThat(store.consistency()).isTrue();
    int[] steps = {1, 2};
    for (int v : steps) {
      store.setLevel(store.level + 1);
      x.domain.inMin(store.level, x, v);
      assertThat(store.consistency()).isTrue();
    }
    store.setLevel(store.level + 1);
    y.domain.inMin(store.level, y, 4);
    assertThat(store.consistency()).isTrue();
    assertThat(z.max()).isEqualTo(2);
    int zBound = -1;
    int xFirst = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == z && trail.kind(e) == AtomicTrail.LE && trail.value(e) == 2) {
        zBound = e;
      }
      if (trail.variable(e) == x && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 1) {
        xFirst = e;
      }
    }
    assertThat(zBound).isNotNegative();
    assertThat(xFirst).isNotNegative();
    EntryList reason = new EntryList();
    assertThat(trail.explain(zBound, reason)).isTrue();
    List<Integer> cited = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      cited.add(reason.get(k));
    }
    assertThat(cited).contains(xFirst).hasSize(2);
    trail.detach();
  }

  /**
   * 2a + b + c <= 1 fails with a, b, c >= 1, which leaves a slack of 2: it drops either a, or b and
   * c. The reason drops the two cheaper terms and cites a >= 1 alone.
   */
  @Test
  void linearReasonDropsTheCheapestTermsFirst() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 5);
    IntVar b = new IntVar(store, "b", 0, 5);
    IntVar c = new IntVar(store, "c", 0, 5);
    AtomicTrail trail = new AtomicTrail(store);
    for (IntVar v : new IntVar[] {a, b, c}) {
      store.setLevel(store.level + 1);
      v.domain.inMin(store.level, v, 1);
    }
    EntryList reason = new EntryList();
    assertThat(
            LinearExplanation.explainFailure(
                trail, new IntVar[] {a, b, c}, new long[] {2, 1, 1}, 1, true, false, reason))
        .isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(trail.variable(reason.get(0))).isSameAs(a);
    trail.detach();
  }

  /**
   * 3x + y - x <= 4, an aggregated row with x at weights of both signs: after y >= 2, the bound x
   * <= 1 follows from 2x <= 4 - 2, and its checked reason is y >= 2.
   */
  @Test
  void checkedLinearReasonMergesAVariableOfBothSigns() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    y.domain.inMin(store.level, y, 2);
    x.domain.inMax(store.level, x, 1);
    int yBound = trail.size() - 2;
    int xBound = trail.size() - 1;
    assertThat(trail.variable(xBound)).isSameAs(x);
    IntVar[] vars = {x, y, x};
    long[] weights = {3, 1, -1};
    EntryList reason = new EntryList();
    assertThat(
            LinearExplanation.explainChecked(trail, xBound, vars, weights, 4, true, false, reason))
        .isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(reason.get(0)).isEqualTo(yBound);
    // x <= 0 does not follow, so the checked reason refuses it
    store.setLevel(store.level + 1);
    x.domain.inMax(store.level, x, 0);
    reason = new EntryList();
    assertThat(
            LinearExplanation.explainChecked(
                trail, trail.size() - 1, vars, weights, 4, true, false, reason))
        .isFalse();
    trail.detach();
  }

  /**
   * 2^62 x + 2^62 y >= 0 with x = y = 1 holds, but its sum, 2^63, overflows a long to a negative
   * number: neither a failure nor a disentailment may be claimed.
   */
  @Test
  void linearReasonsRefuseSumsThatOverflow() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, 1, 1);
    y.domain.in(store.level, y, 1, 1);
    IntVar[] vars = {x, y};
    long[] weights = {1L << 62, 1L << 62};
    EntryList reason = new EntryList();
    assertThat(LinearExplanation.explainFailure(trail, vars, weights, 0, false, true, reason))
        .isFalse();
    LinearForm violated = new LinearForm(vars, weights, -1, LinearForm.LE);
    assertThat(violated.explainEntailed(trail, trail.size(), reason)).isFalse();
    trail.detach();
  }

  @Test
  void holesAreRecordedOnceForEveryDomainClass() {
    recordHolesOnce(new Random(11), false);
  }

  // a backtrack over several levels between beginBacktrack and endBacktrack copies the restored
  // domains into the shadows once at its end: the entries after it must still each remove a value
  @Test
  void holesAreRecordedOnceAfterABatchedBacktrack() {
    recordHolesOnce(new Random(14), true);
  }

  private static void recordHolesOnce(Random rnd, boolean batched) {
    int[] spans = {40, 600, LazyBitSetDomain.MAX_SPAN + 10};
    for (int run = 0; run < 300; run++) {
      Store store = new Store();
      int span = spans[run % spans.length];
      IntVar[] vars = new IntVar[2];
      IntDomain[] initial = new IntDomain[2];
      for (int i = 0; i < 2; i++) {
        vars[i] = new IntVar(store, "x" + i, -5, span - 5);
        for (int k = rnd.nextInt(4); k > 0; k--) {
          int lo = rnd.nextInt(span) - 5;
          vars[i].domain.inComplement(store.level, vars[i], lo, lo + rnd.nextInt(5));
        }
        initial[i] = vars[i].dom().cloneLight();
      }
      AtomicTrail trail = new AtomicTrail(store);
      for (int step = 0; step < 60; step++) {
        if (store.level > 0 && rnd.nextInt(4) == 0) {
          int target = rnd.nextInt(store.level);
          if (batched) {
            trail.beginBacktrack();
          }
          while (store.level > target) {
            store.removeLevel(store.level);
            store.setLevel(store.level - 1);
          }
          if (batched) {
            trail.endBacktrack();
          }
        } else {
          store.setLevel(store.level + 1);
          IntVar x = vars[rnd.nextInt(2)];
          if (x.getSize() > 1) {
            prune(x, store, rnd);
          }
        }
        checkRebuildOnce(trail, vars, initial);
      }
      trail.detach();
    }
  }

  @Test
  void excludedBeforeCitesTheEarliestEntryThatRemovesTheValue() {
    Random rnd = new Random(12);
    int[] spans = {40, 600, (1 << 16) + 10};
    for (int run = 0; run < 90; run++) {
      Store store = new Store();
      int span = spans[run % spans.length];
      IntVar[] vars = new IntVar[2];
      for (int i = 0; i < 2; i++) {
        vars[i] = new IntVar(store, "x" + i, -5, span - 5);
      }
      AtomicTrail trail = new AtomicTrail(store);
      EntryList out = new EntryList();
      for (int step = 0; step < 60; step++) {
        if (store.level > 0 && rnd.nextInt(4) == 0) {
          int target = rnd.nextInt(store.level);
          while (store.level > target) {
            store.removeLevel(store.level);
            store.setLevel(store.level - 1);
          }
        } else {
          store.setLevel(store.level + 1);
          IntVar x = vars[rnd.nextInt(2)];
          if (x.getSize() > 1) {
            prune(x, store, rnd);
          }
        }
        for (int probe = 0; probe < 40; probe++) {
          IntVar x = vars[rnd.nextInt(2)];
          int v = -6 + rnd.nextInt(Math.min(span, 800) + 2);
          int position = rnd.nextInt(trail.size() + 1);
          int expected = -1;
          for (int e = 0; e < position; e++) {
            if (trail.variable(e) == x && removes(trail, e, v)) {
              expected = e;
              break;
            }
          }
          out.clear();
          boolean inRoot = trail.rootDomain(x).contains(v);
          assertThat(trail.excludedBefore(x, v, position, out))
              .as("%s != %d before %d", x.id(), v, position)
              .isEqualTo(!inRoot || expected >= 0);
          assertThat(out.size()).isEqualTo(inRoot && expected >= 0 ? 1 : 0);
          if (out.size() == 1) {
            assertThat(out.get(0)).isEqualTo(expected);
          }
        }
      }
      trail.detach();
    }
  }

  @Test
  void entryIndexAgreesWithAMap() {
    Random rnd = new Random(13);
    EntryIndex index = new EntryIndex();
    java.util.Map<Long, Integer> expected = new java.util.HashMap<>();
    for (int step = 0; step < 200_000; step++) {
      int variable = rnd.nextInt(40);
      int value = rnd.nextInt(60) - 30;
      long k = ((long) variable << 32) | (value & 0xffffffffL);
      if (rnd.nextInt(3) == 0) {
        index.remove(variable, value);
        expected.remove(k);
      } else if (rnd.nextBoolean()) {
        index.put(variable, value, step);
        expected.put(k, step);
      }
      assertThat(index.get(variable, value)).isEqualTo(expected.getOrDefault(k, -1));
    }
    for (var e : expected.entrySet()) {
      assertThat(index.get((int) (e.getKey() >>> 32), (int) (long) e.getKey()))
          .isEqualTo(e.getValue());
    }
  }

  /**
   * x + y = 5 with x in {0, 5} and y in 1..4: the bounds allow the sum (1..9), but x has no value
   * in the window 1..4 that y leaves it. SumWeight fails in its pruning of x, and the failure is
   * explained by y's two bounds alone (x's holes are in its root domain), not by the generic
   * reason.
   */
  @Test
  void sumWeightExplainsAFailureInAHole() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    x.addDom(5, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    SumWeight sum = new SumWeight(new IntVar[] {x, y}, new int[] {1, 1}, 5);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(sum);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    y.domain.in(store.level, y, 1, 4);
    EntryList out = new EntryList();
    assertThat(sum.explainFailure(trail, out)).isTrue();
    assertThat(out.size()).isEqualTo(2);
    for (int k = 0; k < out.size(); k++) {
      assertThat(trail.variable(out.get(k))).isSameAs(y);
    }
    trail.detach();
  }

  /**
   * x + y = 5 with x and y in {1, 3}: each variable has a value in the window the other leaves it
   * (2..4), but no two values sum to 5. LinearIntDom fails there; the failure is explained by the
   * bounds and the removal of 2 from both, and every solution of x + y = 5 over 0..5 breaks one of
   * the cited atoms. A caller that does not know the domains fail (Knapsack) gets no reason.
   */
  @Test
  void linearFailureWithEveryWindowLeftIsExplained() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    for (IntVar v : new IntVar[] {x, y}) {
      v.domain.in(store.level, v, 1, 3);
      v.domain.inComplement(store.level, v, 2);
    }
    EntryList out = new EntryList();
    IntVar[] vars = {x, y};
    long[] weights = {1, 1};
    // without knowing that the domains fail, the windows are no reason
    assertThat(LinearExplanation.explainFailure(trail, vars, weights, 5, true, true, out))
        .isFalse();
    assertThat(out.size()).isZero();
    assertThat(LinearExplanation.explainDomainFailure(trail, vars, weights, 5, out)).isTrue();
    for (int a = 0; a <= 5; a++) {
      boolean broken = false;
      for (int k = 0; k < out.size(); k++) {
        int e = out.get(k);
        broken |=
            trail.variable(e) == x && removes(trail, e, a)
                || trail.variable(e) == y && removes(trail, e, 5 - a);
      }
      assertThat(broken).as("x = %d, y = %d", a, 5 - a).isTrue();
    }
    trail.detach();
  }

  @Test
  void elementFailureCitesTheFewerAtoms() {
    Store store = new Store();
    int n = 200;
    int[] list = new int[n];
    for (int j = 0; j < n; j++) {
      list[j] = j % 4;
    }
    IntVar index = new IntVar(store, "index", 1, n);
    IntVar value = new IntVar(store, "value", 0, 3);
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    for (int c = 0; c < 3; c++) {
      value.domain.inComplement(store.level, value, c);
    }
    // the index leaves out every position of constant 3 and 40 positions of constant 0
    store.setLevel(store.level + 1);
    for (int j = 0; j < n; j++) {
      if (list[j] == 3 || list[j] == 0 && j < 160) {
        index.domain.inComplement(store.level, index, j + 1);
      }
    }
    EntryList out = new EntryList();
    assertThat(ElementExplanation.explainFailure(trail, index, list, value, 0, out)).isTrue();
    // at most 3 atoms of the value and 50 of the index, against 90 of the index first
    assertThat(out.size()).isLessThanOrEqualTo(53);
    for (int j = 0; j < n; j++) {
      boolean covered = false;
      for (int k = 0; k < out.size(); k++) {
        int e = out.get(k);
        covered |=
            trail.variable(e) == index && removes(trail, e, j + 1)
                || trail.variable(e) == value && removes(trail, e, list[j]);
      }
      assertThat(covered).as("position %d", j).isTrue();
    }
    trail.detach();
  }

  /**
   * value = list[index] with the value fixed to 31 and list[1] fixed to 16 after list[1] <= 20: the
   * index drops 1 because list[1] stays below 31, so the reason is value >= 31 and the weakest
   * bound list[1] <= 20, not both bounds of both variables, which would tie a learnt clause to the
   * exact value of list[1] (binpack nogoods naming the bin of every earlier item).
   */
  @Test
  void disjointElementPositionCitesTheSeparatingBounds() {
    // the FlatZinc front end turns them off under -f; a test of it may have run before
    ShiftExplanation.setSplitBounds(true);
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 2);
    IntVar a = new IntVar(store, "a", 0, 40);
    IntVar b = new IntVar(store, "b", 0, 40);
    IntVar value = new IntVar(store, "value", 0, 40);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new ElementVariable(index, new IntVar[] {a, b}, value, 0));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.inMax(store.level, a, 20);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.in(store.level, a, 16, 16);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    value.domain.in(store.level, value, 31, 31);
    assertThat(store.consistency()).isTrue();
    assertThat(index.value()).isEqualTo(2);
    int removal = trail.lastEntry(index, trail.size());
    EntryList reason = new EntryList();
    assertThat(trail.explain(removal, reason)).isTrue();
    List<String> atoms = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      int e = reason.get(k);
      if (trail.variable(e) == index) {
        continue;
      }
      String op =
          switch (trail.kind(e)) {
            case AtomicTrail.GE -> ">=";
            case AtomicTrail.LE -> "<=";
            default -> "!=";
          };
      atoms.add(trail.variable(e).id() + op + trail.value(e));
    }
    assertThat(atoms).containsExactlyInAnyOrder("value>=31", "a<=20");
    trail.detach();
  }

  /**
   * x = y with x over 0..100000 and y over three values spread over it (a cost looked up in an
   * array): once x has lost those three values the domains are disjoint, and the reason is the
   * three removals, not every atom of both domains. The values outside y's root domain need no
   * reason, so the walk over the common range must not give up on its width (liner-sf-repositioning
   * fm3_3: 998 atoms per reason of its reified equalities).
   */
  @Test
  void disjointWideSparseDomainsCiteOnlyTheRemovals() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 100_000);
    IntVar y = new IntVar(store, "y", 10, 10);
    y.addDom(60_000, 60_000);
    y.addDom(90_000, 90_000);
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    for (int v : new int[] {10, 60_000, 90_000}) {
      x.domain.inComplement(store.level, x, v);
    }
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, 5);
    EntryList out = new EntryList();
    assertThat(ShiftExplanation.disjointBefore(trail, trail.size(), x, y, 0, out)).isTrue();
    List<Integer> values = new ArrayList<>();
    for (int k = 0; k < out.size(); k++) {
      int e = out.get(k);
      if (trail.variable(e) == x && trail.kind(e) == AtomicTrail.NE) {
        values.add(trail.value(e));
      }
    }
    assertThat(values).containsExactlyInAnyOrder(10, 60_000, 90_000);
    assertThat(out.size()).isLessThanOrEqualTo(5);
    // x >= 60001 (60000 is gone) is explained by x != 60000, x != 10 and x >= 5: y has no other
    // value up to 60000
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, 60_000);
    out.clear();
    assertThat(ShiftExplanation.explain(trail, trail.lastEntry(x, trail.size()), x, y, 0, out))
        .isTrue();
    assertThat(out.size()).isLessThanOrEqualTo(3);
    trail.detach();
  }

  private static boolean removes(AtomicTrail trail, int e, int v) {
    int a = trail.value(e);
    return switch (trail.kind(e)) {
      case AtomicTrail.GE -> a > v;
      case AtomicTrail.LE -> a < v;
      default -> a == v;
    };
  }

  // removes a value, a range or values outside a set, or raises a bound, at the current level
  private static void prune(IntVar x, Store store, Random rnd) {
    int a = x.min() + rnd.nextInt(Math.min(x.max() - x.min() + 1, 700));
    int b = a + rnd.nextInt(6);
    switch (rnd.nextInt(5)) {
      case 0 -> x.domain.inComplement(store.level, x, x.dom().nextValue(a));
      case 1 -> {
        if (x.min() < a || b < x.max()) {
          x.domain.inComplement(store.level, x, a, b);
        }
      }
      case 2 -> {
        IntDomain keep = x.dom().subtract(a, b);
        keep = keep.subtract(a + 20, b + 20);
        if (!keep.isEmpty()) {
          x.domain.in(store.level, x, keep);
        }
      }
      case 3 -> x.domain.inMin(store.level, x, Math.min(x.dom().nextValue(a), x.max()));
      default -> x.domain.inMax(store.level, x, Math.max(x.min(), b - 30));
    }
  }

  // rebuilds the domains from the entries, each of which must remove a value
  private static void checkRebuildOnce(AtomicTrail trail, IntVar[] vars, IntDomain[] initial) {
    for (int i = 0; i < vars.length; i++) {
      IntDomain d = initial[i];
      for (int e = 0; e < trail.size(); e++) {
        if (trail.variable(e) == vars[i]) {
          IntDomain next = apply(d, trail, e);
          assertThat(next.getSize()).as("entry %s", trail.atomString(e)).isLessThan(d.getSize());
          d = next;
        }
      }
      assertThat(d.eq(vars[i].dom())).as("%s rebuilt %s", vars[i], d).isTrue();
    }
  }

  private static int dive(Function<Store, Model> generator, Random rnd) {
    Store store = new Store();
    Model model = generator.apply(store);
    IntDomain[] initial = new IntDomain[model.vars.length];
    for (int i = 0; i < initial.length; i++) {
      initial[i] = model.vars[i].dom().cloneLight();
    }
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(model.constraint);
    int checked = 0;
    int base = store.level;
    for (int depth = 0; depth < 8; depth++) {
      store.setLevel(store.level + 1);
      if (depth > 0) {
        decide(model.vars, rnd);
      }
      boolean ok = store.consistency();
      if (!ok) {
        if (store.recentlyFailedConstraint == model.constraint) {
          checkFailure(trail, model, initial);
          checked++;
        }
        break;
      }
      checkRebuild(trail, model.vars, initial);
      checked += checkReasons(trail, model, initial);
    }
    while (store.level > base) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      checkRebuild(trail, model.vars, initial);
    }
    trail.detach();
    return checked;
  }

  private static void decide(IntVar[] vars, Random rnd) {
    IntVar x = vars[rnd.nextInt(vars.length)];
    if (x.singleton()) {
      return;
    }
    int v = x.min() + rnd.nextInt(x.max() - x.min() + 1);
    Store store = x.getStore();
    switch (rnd.nextInt(4)) {
      case 0 -> {
        if (x.domain.contains(v)) {
          x.domain.in(store.level, x, v, v);
        }
      }
      case 1 -> {
        if (x.domain.contains(v) && !x.singleton()) {
          x.domain.inComplement(store.level, x, v);
        }
      }
      case 2 -> x.domain.inMax(store.level, x, Math.max(v, x.min()));
      default -> x.domain.inMin(store.level, x, Math.min(v, x.max()));
    }
  }

  private static IntDomain apply(IntDomain d, AtomicTrail trail, int entry) {
    int v = trail.value(entry);
    return switch (trail.kind(entry)) {
      case AtomicTrail.GE -> d.intersect(v, IntDomain.MAX_INT);
      case AtomicTrail.LE -> d.intersect(IntDomain.MIN_INT, v);
      default -> d.subtract(v);
    };
  }

  private static void checkRebuild(AtomicTrail trail, IntVar[] vars, IntDomain[] initial) {
    for (int i = 0; i < vars.length; i++) {
      IntDomain d = initial[i];
      for (int e = 0; e < trail.size(); e++) {
        if (trail.variable(e) == vars[i]) {
          d = apply(d, trail, e);
        }
      }
      assertThat(d.eq(vars[i].dom())).as("%s rebuilt %s", vars[i], d).isTrue();
    }
  }

  private static int checkReasons(AtomicTrail trail, Model model, IntDomain[] initial) {
    EntryList reason = new EntryList();
    int checked = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) != model.constraint) {
        continue;
      }
      reason.clear();
      trail.genericReason(e, reason);
      checkImplied(trail, model, initial, e, reason);
      reason.clear();
      trail.explain(e, reason);
      checkImplied(trail, model, initial, e, reason);
      checked++;
    }
    return checked;
  }

  private static void checkFailure(AtomicTrail trail, Model model, IntDomain[] initial) {
    EntryList reason = new EntryList();
    trail.explainFailure(model.constraint, reason);
    IntDomain[] box = initial.clone();
    for (int k = 0; k < reason.size(); k++) {
      int r = reason.get(k);
      int i = indexOf(model.vars, trail.variable(r));
      box[i] = apply(box[i], trail, r);
    }
    assertThat(anySolution(box, 0, new int[box.length], model.relation))
        .as("the failure reason of %s has a solution", model.constraint)
        .isFalse();
  }

  private static boolean anySolution(IntDomain[] box, int i, int[] t, Predicate<int[]> relation) {
    if (i == box.length) {
      return relation.test(t);
    }
    for (int v = box[i].min(); v <= box[i].max(); v++) {
      if (box[i].contains(v)) {
        t[i] = v;
        if (anySolution(box, i + 1, t, relation)) {
          return true;
        }
      }
    }
    return false;
  }

  private static void checkImplied(
      AtomicTrail trail, Model model, IntDomain[] initial, int e, EntryList reason) {
    {
      IntDomain[] box = initial.clone();
      for (int k = 0; k < reason.size(); k++) {
        int r = reason.get(k);
        assertThat(r).isLessThan(e);
        int i = indexOf(model.vars, trail.variable(r));
        box[i] = apply(box[i], trail, r);
      }
      int target = indexOf(model.vars, trail.variable(e));
      int[] t = new int[box.length];
      assertThat(enumerate(box, 0, t, model.relation, trail, e, target))
          .as("reason of %s does not imply it", trail.atomString(e))
          .isTrue();
    }
  }

  private static boolean enumerate(
      IntDomain[] box,
      int i,
      int[] t,
      Predicate<int[]> relation,
      AtomicTrail trail,
      int e,
      int target) {
    if (i == box.length) {
      if (!relation.test(t)) {
        return true;
      }
      int v = trail.value(e);
      return switch (trail.kind(e)) {
        case AtomicTrail.GE -> t[target] >= v;
        case AtomicTrail.LE -> t[target] <= v;
        default -> t[target] != v;
      };
    }
    if (box[i].isEmpty()) {
      return true;
    }
    for (int v = box[i].min(); v <= box[i].max(); v++) {
      if (box[i].contains(v)) {
        t[i] = v;
        if (!enumerate(box, i + 1, t, relation, trail, e, target)) {
          return false;
        }
      }
    }
    return true;
  }

  private static int indexOf(IntVar[] vars, IntVar x) {
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] == x) {
        return i;
      }
    }
    throw new IllegalStateException(x + " is not in the model");
  }

  // the reservoir's relation: precedences t[to] >= t[from] + lag, the level after every event
  private static boolean reservoirHolds(
      int[] t, int[] change, int initial, int min, int max, int[][] precedences) {
    for (int[] p : precedences) {
      if (t[p[1]] < t[p[0]] + p[2]) {
        return false;
      }
    }
    if (initial < min || initial > max) {
      return false;
    }
    for (int x = 0; x < change.length; x++) {
      int level = initial;
      for (int y = 0; y < change.length; y++) {
        if (t[y] <= t[x]) {
          level += change[y];
        }
      }
      if (level < min || level > max) {
        return false;
      }
    }
    return true;
  }

  // a reservoir of five events over times 0..5, some with precedences or a shared time
  private static Model reservoirModel(Store s, Random rnd) {
    int n = 5;
    IntVar[] v = new IntVar[n];
    for (int i = 0; i < n; i++) {
      v[i] = new IntVar(s, "t" + i, 0, 5);
    }
    IntVar[] times = v.clone();
    boolean shared = rnd.nextInt(5) == 0;
    if (shared) {
      times[4] = times[0];
    }
    int[] change = new int[n];
    for (int i = 0; i < n; i++) {
      change[i] = rnd.nextInt(7) - 3;
    }
    int initial = rnd.nextInt(3);
    int min = 0;
    int max = 2 + rnd.nextInt(3);
    int[][] precedences = new int[rnd.nextBoolean() ? 0 : 1 + rnd.nextInt(3)][];
    IntVar[] from = new IntVar[precedences.length];
    IntVar[] to = new IntVar[precedences.length];
    int[] lag = new int[precedences.length];
    for (int k = 0; k < precedences.length; k++) {
      int a = rnd.nextInt(4);
      int b = (a + 1 + rnd.nextInt(3)) % 4;
      precedences[k] = new int[] {a, b, rnd.nextInt(4) - 1};
      from[k] = v[a];
      to[k] = v[b];
      lag[k] = precedences[k][2];
    }
    IntVar[] vars = shared ? Arrays.copyOf(v, 4) : v;
    int[] eventOf = {0, 1, 2, 3, shared ? 0 : 4};
    Predicate<int[]> holds =
        t -> {
          int[] times5 = new int[n];
          for (int i = 0; i < n; i++) {
            times5[i] = t[eventOf[i]];
          }
          return reservoirHolds(times5, change, initial, min, max, precedences);
        };
    return new Model(new Reservoir(times, change, initial, min, max, from, to, lag), holds, vars);
  }

  // whether no assignment of the box the reason allows satisfies the relation
  private static boolean noSolutionUnder(
      AtomicTrail trail, Model model, IntDomain[] initial, EntryList reason) {
    IntDomain[] box = initial.clone();
    for (int k = 0; k < reason.size(); k++) {
      int r = reason.get(k);
      int i = indexOf(model.vars, trail.variable(r));
      box[i] = apply(box[i], trail, r);
    }
    return !anySolution(box, 0, new int[box.length], model.relation);
  }

  /**
   * Dives over a model and checks every atom the constraint propagated, and every failure, by the
   * constraint's own explanation. counts: atoms, own explanations, failures, own failure ones.
   */
  private static void ownDive(Function<Store, Model> generator, Random rnd, int[] counts) {
    Store store = new Store();
    Model model = generator.apply(store);
    IntDomain[] initial = new IntDomain[model.vars.length];
    for (int i = 0; i < initial.length; i++) {
      initial[i] = model.vars[i].dom().cloneLight();
    }
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(model.constraint);
    Explainable c = (Explainable) model.constraint;
    EntryList reason = new EntryList();
    int seen = 0;
    for (int depth = 0; depth < 10; depth++) {
      store.setLevel(store.level + 1);
      if (depth > 0) {
        decide(model.vars, rnd);
      }
      boolean ok;
      try {
        ok = store.consistency();
      } catch (FailException _) {
        ok = false;
      }
      if (!ok) {
        if (store.recentlyFailedConstraint == model.constraint) {
          counts[2]++;
          reason.clear();
          if (c.explainFailure(trail, reason)) {
            counts[3]++;
            assertThat(noSolutionUnder(trail, model, initial, reason))
                .as("the failure reason of %s has a solution", model.constraint)
                .isTrue();
          }
        }
        break;
      }
      for (int e = seen; e < trail.size(); e++) {
        if (trail.reason(e) != model.constraint) {
          continue;
        }
        counts[0]++;
        reason.clear();
        if (c.explain(trail, e, reason)) {
          counts[1]++;
          checkImplied(trail, model, initial, e, reason);
        }
      }
      seen = trail.size();
    }
    trail.detach();
  }

  /**
   * Reservoir explains its bounds and failures itself, by the level just after one event, and every
   * reason implies its atom by enumeration of the box it allows.
   */
  @Test
  void reservoirExplainsItsAtoms() {
    Random rnd = new Random(11);
    int[] counts = new int[4];
    for (int it = 0; it < 3000; it++) {
      ownDive(s -> reservoirModel(s, rnd), rnd, counts);
    }
    assertThat(counts[0]).isGreaterThan(1000);
    assertThat(counts[1]).as("own explanations of %d atoms", counts[0]).isEqualTo(counts[0]);
    assertThat(counts[2]).isGreaterThan(100);
    assertThat(counts[3]).as("own explanations of %d failures", counts[2]).isEqualTo(counts[2]);
  }

  // optional tasks on a resource: four tasks over starts 0..5, presences p0..p3, unary or not
  private static Model optionalModel(Store s, Random rnd, boolean unary) {
    int n = 4;
    IntVar[] v = new IntVar[2 * n];
    int[] d = new int[n];
    int[] r = new int[n];
    IntVar[] durations = new IntVar[n];
    IntVar[] resources = new IntVar[n];
    int limit = unary ? 1 : 2 + rnd.nextInt(2);
    for (int i = 0; i < n; i++) {
      v[i] = new IntVar(s, "s" + i, rnd.nextInt(2), 4 + rnd.nextInt(2));
      v[n + i] = new IntVar(s, "p" + i, 0, 1);
      d[i] = 1 + rnd.nextInt(3);
      r[i] = unary ? 1 : 1 + rnd.nextInt(limit);
      durations[i] = new IntVar(s, d[i], d[i]);
      resources[i] = new IntVar(s, r[i], r[i]);
    }
    IntVar[] starts = Arrays.copyOf(v, n);
    IntVar[] opt = Arrays.copyOfRange(v, n, 2 * n);
    Predicate<int[]> fits =
        t -> {
          int[] use = new int[n];
          for (int i = 0; i < n; i++) {
            use[i] = t[n + i] * r[i];
          }
          return fitsUnder(Arrays.copyOf(t, n), d, use, limit);
        };
    IntVar cap = new IntVar(s, limit, limit);
    Constraint c =
        unary
            ? new CumulativeUnaryOptional(starts, durations, resources, cap, opt, rnd.nextBoolean())
            : new CumulativeOptional(starts, durations, resources, cap, opt);
    return new Model(c, fits, v);
  }

  /**
   * CumulativeOptional and CumulativeUnaryOptional explain their atoms by the time table with a
   * task counted once present: the reasons cite the presences, and an absent task by what it would
   * overlap. Every reason implies its atom by enumeration.
   */
  @Test
  void optionalCumulativesExplainTheirAtoms() {
    Random rnd = new Random(17);
    for (boolean unary : new boolean[] {false, true}) {
      int[] counts = new int[4];
      for (int it = 0; it < 3000; it++) {
        ownDive(s -> optionalModel(s, rnd, unary), rnd, counts);
      }
      assertThat(counts[0]).isGreaterThan(500);
      assertThat(counts[1])
          .as("own explanations of %d atoms", counts[0])
          .isGreaterThan(counts[0] / 2);
      assertThat(counts[3])
          .as("own explanations of %d failures", counts[2])
          .isGreaterThan(counts[2] / 2);
    }
  }

  // a unary resource of five tasks whose uses 0..1 are their presences (the last one present)
  private static Model presenceAsUseModel(Store s, Random rnd) {
    int n = 5;
    IntVar[] v = new IntVar[2 * n - 1];
    int[] d = new int[n];
    IntVar[] starts = new IntVar[n];
    IntVar[] durations = new IntVar[n];
    IntVar[] uses = new IntVar[n];
    for (int i = 0; i < n; i++) {
      starts[i] = new IntVar(s, "s" + i, rnd.nextInt(3), 3 + rnd.nextInt(3));
      v[i] = starts[i];
      d[i] = 1 + rnd.nextInt(3);
      durations[i] = new IntVar(s, d[i], d[i]);
      if (i < n - 1) {
        uses[i] = new IntVar(s, "p" + i, 0, 1);
        v[n + i] = uses[i];
      } else {
        uses[i] = new IntVar(s, 1, 1);
      }
    }
    Predicate<int[]> fits =
        t -> {
          int[] use = new int[n];
          for (int i = 0; i < n; i++) {
            use[i] = i < n - 1 ? t[n + i] : 1;
          }
          return fitsUnder(Arrays.copyOf(t, n), d, use, 1);
        };
    CumulativeUnary unary =
        new CumulativeUnary(starts, durations, uses, new IntVar(s, 1, 1), rnd.nextBoolean(), true);
    unary.setOptionalRules(true);
    return new Model(unary, fits, v);
  }

  /**
   * On a unary resource with presences as uses, the rules over optional tasks (overload and edge
   * finding) set uses to 0, and every atom, those included, has a sound reason of its own.
   */
  @Test
  void unaryOptionalTasksHaveTheirOwnReasons() {
    Random rnd = new Random(23);
    int[] counts = new int[4];
    for (int it = 0; it < 2000; it++) {
      ownDive(s -> presenceAsUseModel(s, rnd), rnd, counts);
    }
    System.out.println("presence as use " + Arrays.toString(counts));
    assertThat(counts[0]).isGreaterThan(1000);
    assertThat(counts[1])
        .as("own explanations of %d atoms", counts[0])
        .isGreaterThan(counts[0] * 9 / 10);
  }

  /**
   * Alternative explains its atoms itself: the chosen interval fixes the others and gives the
   * master its start and duration; candidates that cannot meet the master are absent.
   */
  @Test
  void alternativeExplainsItsAtoms() {
    Store store = new Store();
    IntVar p0 = new IntVar(store, "p0", 0, 1);
    IntVar s0 = new IntVar(store, "s0", 0, 20);
    IntVar d0 = new IntVar(store, "d0", 0, 9);
    IntVar[] p = {new IntVar(store, "p1", 0, 1), new IntVar(store, "p2", 0, 1)};
    IntVar[] s = {new IntVar(store, "s1", 0, 20), new IntVar(store, "s2", 0, 20)};
    IntVar[] d = {new IntVar(store, "d1", 3, 3), new IntVar(store, "d2", 5, 5)};
    Alternative alternative = new Alternative(p0, s0, d0, p, s, d);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(alternative);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    s0.domain.in(store.level, s0, 0, 4);
    s[1].domain.inMin(store.level, s[1], 7);
    assertThat(store.consistency()).isTrue();
    // s2 >= 7 cannot meet s0 <= 4
    assertThat(p[1].max()).isZero();
    store.setLevel(store.level + 1);
    p0.domain.in(store.level, p0, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(p[0].min()).isEqualTo(1);
    assertThat(d0.value()).isEqualTo(3);
    int explained = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == alternative) {
        EntryList reason = new EntryList();
        assertThat(alternative.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        explained++;
      }
    }
    assertThat(explained).isGreaterThanOrEqualTo(4);
    trail.detach();
  }

  /**
   * Unary resources whose start windows, set at one level, leave no schedule. The time table and
   * the energy of windows miss some of these failures, which went to the generic reason; the unary
   * rules explain them by a task they push past its latest start. Every failure has an explanation
   * of its own, and no schedule fits the bounds it cites.
   */
  @Test
  void unaryFailuresHaveTheirOwnSoundExplanation() {
    Random rnd = new Random(5);
    int failures = 0;
    for (int it = 0; it < 20000; it++) {
      int n = 3 + rnd.nextInt(3);
      int[] d = new int[n];
      int[] lo = new int[n];
      int[] hi = new int[n];
      for (int i = 0; i < n; i++) {
        d[i] = 1 + rnd.nextInt(5);
        lo[i] = rnd.nextInt(10);
        hi[i] = lo[i] + rnd.nextInt(6);
      }
      Store store = new Store();
      IntVar[] s = new IntVar[n];
      IntVar[] durations = new IntVar[n];
      IntVar[] resources = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, 0, 20);
        durations[i] = new IntVar(store, d[i], d[i]);
        resources[i] = new IntVar(store, 1, 1);
      }
      CumulativeUnary unary = new CumulativeUnary(s, durations, resources, new IntVar(store, 1, 1));
      store.impose(unary);
      assertThat(store.consistency()).isTrue();
      AtomicTrail trail = new AtomicTrail(store);
      store.setLevel(store.level + 1);
      boolean consistent;
      try {
        for (int i = 0; i < n; i++) {
          s[i].domain.in(store.level, s[i], lo[i], hi[i]);
        }
        consistent = store.consistency();
      } catch (FailException _) {
        consistent = false;
      }
      if (consistent || store.recentlyFailedConstraint != unary) {
        trail.detach();
        continue;
      }
      failures++;
      EntryList reason = new EntryList();
      assertThat(unary.explainFailure(trail, reason)).as("instance %d", it).isTrue();
      // the bounds cited, from the starts' initial domains 0..20
      int[] min = new int[n];
      int[] max = new int[n];
      Arrays.fill(max, 20);
      for (int k = 0; k < reason.size(); k++) {
        int e = reason.get(k);
        for (int i = 0; i < n; i++) {
          if (trail.variable(e) == s[i]) {
            if (trail.kind(e) == AtomicTrail.GE) {
              min[i] = Math.max(min[i], trail.value(e));
            } else if (trail.kind(e) == AtomicTrail.LE) {
              max[i] = Math.min(max[i], trail.value(e));
            }
          }
        }
      }
      assertThat(schedules(min, max, d, new int[n], 0)).as("instance %d", it).isFalse();
      trail.detach();
    }
    assertThat(failures).isGreaterThan(100);
  }

  // whether the tasks fit on one machine with starts within [min, max]
  private static boolean schedules(int[] min, int[] max, int[] d, int[] start, int i) {
    if (i == d.length) {
      return true;
    }
    for (int t = min[i]; t <= max[i]; t++) {
      boolean free = true;
      for (int k = 0; k < i && free; k++) {
        free = t + d[i] <= start[k] || start[k] + d[k] <= t;
      }
      if (free) {
        start[i] = t;
        if (schedules(min, max, d, start, i + 1)) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * nvalue and at_most removals with reasons of their own: the variables fixed to other values
   * (gfd-schedule had a million generic reasons of 64 atoms from these two constraints).
   */
  @Test
  void nvalueAndAtMostRemovalsHaveTheirOwnReason() {
    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 6);
    }
    IntVar n = new IntVar(store, "n", 0, 2);
    Constraint values = new Values(x, n);
    Constraint atMost = new AtMost(x, 1, 5);
    store.impose(values);
    store.impose(atMost);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x[0].domain.in(store.level, x[0], 1, 1);
    x[1].domain.in(store.level, x[1], 5, 5);
    x[2].domain.inComplement(store.level, x[2], 3);
    assertThat(store.consistency()).isTrue();
    assertThat(x[2].dom().toString()).isEqualTo("1");
    int explained = 0;
    EntryList reason = new EntryList();
    for (int e = 0; e < trail.size(); e++) {
      Constraint c = trail.reason(e);
      if (c == values || c == atMost) {
        reason.clear();
        assertThat(c instanceof Explainable own && own.explain(trail, e, reason))
            .as("%s for %s", c, trail.atomString(e))
            .isTrue();
        explained++;
      }
    }
    assertThat(explained).isGreaterThanOrEqualTo(6);
    trail.detach();
  }

  /**
   * A bound of a variable over sparse values (cubes, as in routing-flexible) moves past a root hole
   * wider than 4096 values: the linear reason needs no atom for the hole and stays its own (it was
   * the generic reason).
   */
  @Test
  void linearBoundAcrossAWideRootHoleHasItsOwnReason() {
    Store store = new Store();
    IntervalDomain cubes = new IntervalDomain();
    for (int k = 0; k <= 100; k++) {
      cubes.unionAdapt(k * k * k, k * k * k);
    }
    IntVar x = new IntVar(store, "x", cubes);
    IntVar z = new IntVar(store, "z", 0, 100);
    LinearInt sum = new LinearInt(new IntVar[] {x, z}, new int[] {1, 1}, "<=", 1_000_010);
    store.impose(sum);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    z.domain.inMin(store.level, z, 20);
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isEqualTo(99 * 99 * 99);
    int entry = trail.lastEntry(x, trail.size());
    assertThat(trail.reason(entry)).isSameAs(sum);
    EntryList reason = new EntryList();
    assertThat(sum.explain(trail, entry, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(trail.variable(reason.get(0))).isSameAs(z);
    trail.detach();
  }

  /**
   * The index of an ArgMax is fixed, so a later variable is bounded by the first one's maximum and
   * its bound moves past a root hole of more than 256 values (as in tower): the reason needs no
   * atom for the hole and stays its own (it was the generic reason).
   */
  @Test
  void argMaxBoundAcrossAWideRootHoleHasItsOwnReason() {
    Store store = new Store();
    IntVar first = new IntVar(store, "first", 16, 1296);
    IntervalDomain sparse = new IntervalDomain(0, 0);
    sparse.unionAdapt(2000, 3000);
    IntVar later = new IntVar(store, "later", sparse);
    IntVar index = new IntVar(store, "index", 1, 2);
    ArgMax argMax = new ArgMax(new IntVar[] {first, later}, index);
    store.impose(argMax);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    index.domain.in(store.level, index, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(later.max()).isZero();
    int entry = trail.lastEntry(later, trail.size());
    assertThat(trail.reason(entry)).isSameAs(argMax);
    EntryList reason = new EntryList();
    assertThat(argMax.explain(trail, entry, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(1);
    assertThat(trail.variable(reason.get(0))).isSameAs(index);
    trail.detach();
  }

  /**
   * Counted values whose counters are bounded by counting alone: a counter's upper bound from the
   * variables that exclude its value, a counter's lower bound from the variables fixed to it, a
   * value removed because other variables fixed to it reach its counter's upper bound, and a
   * counter's upper bound from the lower bounds of the others. Each reason cites only those atoms
   * (the flow network gave reasons over every variable, and the generic one past its time share).
   */
  @Test
  void cardinalityCountsHaveCountingReasons() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    IntVar[] c = new IntVar[3];
    for (int j = 0; j < c.length; j++) {
      c[j] = new IntVar(store, "c" + (j + 1), 0, 4);
    }
    GCC gcc = new GCC(x, c);
    store.impose(gcc);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    EntryList reason = new EntryList();
    // x0, x1 != 1: c1 <= 2 by the two exclusions
    store.setLevel(store.level + 1);
    x[0].domain.inComplement(store.level, x[0], 1);
    x[1].domain.inComplement(store.level, x[1], 1);
    assertThat(store.consistency()).isTrue();
    assertThat(c[0].max()).isEqualTo(2);
    int entry = trail.lastEntry(c[0], trail.size());
    assertThat(gcc.explain(trail, entry, reason)).isTrue();
    assertThat(variables(trail, reason)).containsExactlyInAnyOrder(x[0], x[1]);
    // x2 = x3 = 1: c1 >= 2 by the two fixed variables
    store.setLevel(store.level + 1);
    x[2].domain.in(store.level, x[2], 1, 1);
    x[3].domain.in(store.level, x[3], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(c[0].min()).isEqualTo(2);
    entry = trail.lastEntry(c[0], trail.size());
    reason.clear();
    assertThat(gcc.explain(trail, entry, reason)).isTrue();
    assertThat(variables(trail, reason)).containsOnly(x[2], x[3]);
    trail.detach();

    // c2 >= 3 leaves at most one variable for value 1: c1 <= 1 by that lower bound
    store = new Store();
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    for (int j = 0; j < c.length; j++) {
      c[j] = new IntVar(store, "c" + (j + 1), 0, 4);
    }
    gcc = new GCC(x, c);
    store.impose(gcc);
    assertThat(store.consistency()).isTrue();
    trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c[1].domain.inMin(store.level, c[1], 3);
    assertThat(store.consistency()).isTrue();
    assertThat(c[0].max()).isEqualTo(1);
    entry = trail.lastEntry(c[0], trail.size());
    reason.clear();
    assertThat(gcc.explain(trail, entry, reason)).isTrue();
    assertThat(variables(trail, reason)).containsExactly(c[1]);
    trail.detach();

    // a network over more than 2^20 arcs, which the flow does not explain: the counting reason
    // still does
    store = new Store();
    x = new IntVar[1100];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 1000);
    }
    c = new IntVar[1000];
    for (int j = 0; j < c.length; j++) {
      c[j] = new IntVar(store, "c" + (j + 1), 0, x.length);
    }
    gcc = new GCC(x, c);
    store.impose(gcc);
    assertThat(store.consistency()).isTrue();
    trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    for (int i = 1; i < x.length; i++) {
      x[i].domain.inComplement(store.level, x[i], 1);
    }
    assertThat(store.consistency()).isTrue();
    assertThat(c[0].max()).isEqualTo(1);
    entry = trail.lastEntry(c[0], trail.size());
    reason.clear();
    assertThat(gcc.explain(trail, entry, reason)).isTrue();
    assertThat(reason.size()).isEqualTo(x.length - 1);
    trail.detach();
  }

  /**
   * A counter's upper bound from the lower bounds of the other counters, over a network the flow
   * does not explain (more than 2^20 arcs; on nmseq, where the counters are also counted variables,
   * the flow ran out of its time share instead): c2 >= 1099 leaves one of the 1100 variables for
   * value 1, and the reason is that lower bound alone, not the generic one.
   */
  @Test
  void cardinalityCounterBoundFromTheOtherCounters() {
    Store store = new Store();
    IntVar[] x = new IntVar[1100];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 1000);
    }
    IntVar[] c = new IntVar[1000];
    for (int j = 0; j < c.length; j++) {
      c[j] = new IntVar(store, "c" + (j + 1), 0, x.length);
    }
    GCC gcc = new GCC(x, c);
    store.impose(gcc);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c[1].domain.inMin(store.level, c[1], x.length - 1);
    assertThat(store.consistency()).isTrue();
    assertThat(c[0].max()).isEqualTo(1);
    int entry = trail.lastEntry(c[0], trail.size());
    EntryList reason = new EntryList();
    assertThat(gcc.explain(trail, entry, reason)).isTrue();
    assertThat(variables(trail, reason)).containsExactly(c[1]);
    assertThat(trail.minBefore(c[1], entry)).isEqualTo(x.length - 1);
    trail.detach();
  }

  private static List<IntVar> variables(AtomicTrail trail, EntryList reason) {
    List<IntVar> vars = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      if (!vars.contains(trail.variable(reason.get(k)))) {
        vars.add(trail.variable(reason.get(k)));
      }
    }
    return vars;
  }

  /**
   * The diffn profile rule: a and b, of height 1 and width 2, both at x = 0 in a strip of height 2,
   * leave no room at x in 0..1 for r, whose x already lost 2. The rule removes 0..1 and the domain
   * moves on to 3, so the reason of x >= 3 cites the hole x != 2 besides the bounds of a and b
   * (pillars-and-planks, cargo).
   */
  @Test
  void diffnProfileReasonCitesTheHolesItsBoundSkipped() {
    Store store = new Store();
    IntVar rx = new IntVar(store, "rx", 0, 5);
    IntVar ax = new IntVar(store, "ax", 0, 3);
    IntVar bx = new IntVar(store, "bx", 0, 3);
    IntVar[] x = {rx, ax, bx};
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 1);
    }
    IntVar one = new IntVar(store, 1, 1);
    IntVar two = new IntVar(store, 2, 2);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(new Diffn(x, y, new IntVar[] {one, two, two}, new IntVar[] {one, one, one}));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    rx.domain.inComplement(store.level, rx, 2);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    ax.domain.inMax(store.level, ax, 0);
    bx.domain.inMax(store.level, bx, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(rx.min()).isEqualTo(3);
    int bound = -1;
    int hole = -1;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.variable(e) == rx && trail.kind(e) == AtomicTrail.GE && trail.value(e) == 3) {
        bound = e;
      }
      if (trail.variable(e) == rx && trail.kind(e) == AtomicTrail.NE && trail.value(e) == 2) {
        hole = e;
      }
    }
    assertThat(bound).isNotNegative();
    assertThat(hole).isNotNegative();
    EntryList reason = new EntryList();
    assertThat(trail.explain(bound, reason)).isTrue();
    List<Integer> cited = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      cited.add(reason.get(k));
    }
    assertThat(cited).contains(hole);
    trail.detach();
  }

  /**
   * Random dives of bound changes, single removals and intersections with domains with holes, and
   * backtracks over one or several levels: after every step the shadow of every variable is its
   * domain. The shadows follow the atoms on the trail instead of copying the domains.
   */
  @Test
  void shadowsFollowTheDomainsThroughChangesAndBacktracks() {
    Random rnd = new Random(7);
    for (int run = 0; run < 300; run++) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int k = 0; k < x.length; k++) {
        int lo = rnd.nextInt(20) - 10;
        x[k] = new IntVar(store, "x" + k, lo, lo + 5 + rnd.nextInt(k == 3 ? 200 : 40));
        for (int h = rnd.nextInt(4); h > 0; h--) {
          int v = x[k].min() + 1 + rnd.nextInt(x[k].max() - x[k].min() - 1);
          x[k].domain.subtractAdapt(v);
          x[k].refreshBounds();
        }
      }
      AtomicTrail trail = new AtomicTrail(store);
      // the shadows are kept only to check the direct recording against them
      trail.checkDirectChanges();
      int base = store.level;
      for (int step = 0; step < 60; step++) {
        if (store.level > base && rnd.nextInt(4) == 0) {
          int to = base + 1 + rnd.nextInt(store.level - base);
          boolean deferred = rnd.nextBoolean();
          if (deferred) {
            trail.beginBacktrack();
          }
          for (int l = store.level; l >= to; l--) {
            store.removeLevel(l);
          }
          store.setLevel(to - 1);
          if (deferred) {
            trail.endBacktrack();
          }
        } else {
          store.setLevel(store.level + 1);
          IntVar y = x[rnd.nextInt(x.length)];
          int v = y.min() + rnd.nextInt(y.max() - y.min() + 1);
          try {
            switch (rnd.nextInt(4)) {
              case 0 -> y.domain.inMin(store.level, y, v);
              case 1 -> y.domain.inMax(store.level, y, v);
              case 2 -> y.domain.inComplement(store.level, y, v);
              default -> {
                int lo = y.min() + rnd.nextInt(3);
                IntervalDomain d = new IntervalDomain(lo, Math.max(lo, y.max() - rnd.nextInt(3)));
                for (int h = rnd.nextInt(5); h > 0 && d.getSize() > 2; h--) {
                  d.subtractAdapt(d.min() + 1 + rnd.nextInt(d.max() - d.min() - 1));
                }
                y.domain.in(store.level, y, d);
              }
            }
          } catch (FailException e) {
            store.removeLevel(store.level);
            store.setLevel(store.level - 1);
          }
        }
        for (IntVar y : x) {
          trail.checkShadow(y);
        }
      }
      trail.detach();
    }
  }

  @Test
  void directAtomsAreTheShadowDiff() {
    // option B of the LCG cost study (osolpro #685): the atoms of a change are written from what
    // the domain reports of it; in check mode the trail also keeps its shadows and throws when the
    // two disagree. Every kind of narrowing of every domain kind, several per level, with
    // backtracks in between.
    Random rnd = new Random(20261126);
    for (int run = 0; run < 300; run++) {
      Store s = new Store();
      List<IntVar> xs = new ArrayList<>();
      for (int k = 0; k < 4; k++) {
        switch (rnd.nextInt(4)) {
          case 0 -> xs.add(newVar(s, "x" + k, rnd));
          case 1 -> {
            IntVar x = new IntVar(s, "x" + k, new SmallDenseDomain(-5, 20));
            x.domain.subtractAdapt(rnd.nextInt(26) - 5);
            x.refreshBounds();
            xs.add(x);
          }
          case 2 -> xs.add(new IntVar(s, "x" + k, new LazyBitSetDomain(-10, 90)));
          default -> xs.add(holey(s, "x" + k, -20, 300, rnd));
        }
      }
      AtomicTrail trail = new AtomicTrail(s);
      trail.checkDirectChanges();
      int depth = 0;
      for (int step = 0; step < 60; step++) {
        if (depth > 0 && rnd.nextInt(4) == 0) {
          s.removeLevel(s.level);
          s.setLevel(s.level - 1);
          depth--;
          continue;
        }
        s.setLevel(s.level + 1);
        depth++;
        try {
          for (int c = rnd.nextInt(3) + 1; c > 0; c--) {
            narrow(s, xs.get(rnd.nextInt(xs.size())), rnd);
          }
        } catch (FailException e) {
          s.removeLevel(s.level);
          s.setLevel(s.level - 1);
          depth--;
        }
      }
      while (depth-- > 0) {
        s.removeLevel(s.level);
        s.setLevel(s.level - 1);
      }
    }
  }

  private static void narrow(Store s, IntVar x, Random rnd) {
    int lo = x.min();
    int span = x.max() - lo + 1;
    int a = lo + rnd.nextInt(span);
    int b = Math.min(x.max(), a + rnd.nextInt(Math.max(1, span / 3)));
    switch (rnd.nextInt(7)) {
      case 0 -> x.domain.inMin(s.level, x, a);
      case 1 -> x.domain.inMax(s.level, x, a);
      case 2 -> x.domain.in(s.level, x, Math.min(a, b - 1), b);
      case 3 -> x.domain.inComplement(s.level, x, a);
      case 4 -> x.domain.inComplement(s.level, x, a, b);
      case 5 -> {
        IntervalDomain d = new IntervalDomain();
        for (int v = lo - 1; v <= x.max() + 1; v += 1 + rnd.nextInt(3)) {
          int w = v + rnd.nextInt(3);
          d.unionAdapt(v, w);
          v = w + 1;
        }
        x.domain.in(s.level, x, d);
      }
      default -> x.domain.inValue(s.level, x, x.dom().getRandomValue());
    }
  }

  /**
   * #1038: a constraint that raises the level before the first propagation, such as Alldistinct,
   * hid the root domain of a variable created after the trail whose domain is changed in place: the
   * domain it was first pruned to became its root domain.
   */
  @Test
  void lateVariableChangedInPlaceKeepsItsRootDomain() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 1, 3);
    IntVar b = new IntVar(store, "b", 1, 3);
    AtomicTrail trail = new AtomicTrail(store);
    IntVar x = new IntVar(store, "x", new LazyBitSetDomain(0, 134));
    store.impose(new Alldistinct(new IntVar[] {a, b}));
    store.impose(new LinearInt(new IntVar[] {x, a}, new int[] {1, 1}, ">=", 91));
    assertThat(store.consistency()).isTrue();
    assertThat(store.level).isEqualTo(1);
    assertThat(x.min()).isEqualTo(88);
    assertThat(trail.rootDomain(x).min()).isZero();
    assertThat(trail.rootDomain(x).max()).isEqualTo(134);
  }

  /**
   * A late variable changed in place keeps its root domain also when the level is raised by a
   * search or the LCG solver ({@code store.setLevel}) instead of by {@code Store.consistency}, when
   * it is first changed several levels above the root, and when the trail starts above level 0: the
   * root domain was the domain it was first pruned to.
   */
  @Test
  void lateVariableChangedInPlaceKeepsItsRootDomainWhateverRaisesTheLevel() {
    for (int startLevel = 0; startLevel <= 2; startLevel++) {
      for (int depth = 1; depth <= 3; depth++) {
        Store store = new Store();
        IntVar a = new IntVar(store, "a", 0, 200);
        store.setLevel(startLevel);
        AtomicTrail trail = new AtomicTrail(store);
        IntVar x = new IntVar(store, "x", new LazyBitSetDomain(0, 134));
        store.impose(new LinearInt(new IntVar[] {x, a}, new int[] {1, 1}, ">=", 91));
        assertThat(store.consistency()).isTrue();
        for (int d = 1; d <= depth; d++) {
          store.setLevel(store.level + 1);
          a.domain.inMax(store.level, a, 10 - d);
          x.domain.inComplement(store.level, x, 120 + d);
          assertThat(store.consistency()).isTrue();
        }
        String at = "start level " + startLevel + ", depth " + depth;
        assertThat(x.min()).as(at).isEqualTo(81 + depth);
        IntDomain root = trail.rootDomain(x);
        assertThat(root.min()).as(at).isZero();
        assertThat(root.max()).as(at).isEqualTo(134);
        assertThat(root.getSize()).as(at).isEqualTo(135);
      }
    }
  }
}
