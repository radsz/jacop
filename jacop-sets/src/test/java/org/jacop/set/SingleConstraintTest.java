/*
 * SingleConstraintTest.java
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

package org.jacop.set;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.stream.IntStream;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.In;
import org.jacop.constraints.Not;
import org.jacop.constraints.Reified;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.set.SetImposeGroundingHarness.Case;
import org.jacop.set.SetImposeGroundingHarness.Spec;
import org.jacop.set.constraints.AdiffBeqC;
import org.jacop.set.constraints.AdisjointB;
import org.jacop.set.constraints.AeqS;
import org.jacop.set.constraints.AinB;
import org.jacop.set.constraints.AinS;
import org.jacop.set.constraints.AintersectBeqC;
import org.jacop.set.constraints.AleB;
import org.jacop.set.constraints.AllDisjoint;
import org.jacop.set.constraints.AltB;
import org.jacop.set.constraints.AunionBeqC;
import org.jacop.set.constraints.CardA;
import org.jacop.set.constraints.CardAeqX;
import org.jacop.set.constraints.ChannelBoolSet;
import org.jacop.set.constraints.ChannelIntSet;
import org.jacop.set.constraints.EinA;
import org.jacop.set.constraints.ElementSet;
import org.jacop.set.constraints.ElementSetVariable;
import org.jacop.set.constraints.Match;
import org.jacop.set.constraints.PartitionSet;
import org.jacop.set.constraints.SetMirror;
import org.jacop.set.constraints.SinA;
import org.jacop.set.constraints.SumWeightedSet;
import org.jacop.set.constraints.XeqA;
import org.jacop.set.constraints.XinA;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetDomainValueEnumeration;
import org.jacop.set.core.SetVar;
import org.junit.jupiter.api.Test;

/** Tests of single set constraints and of the set domain. */
class SingleConstraintTest {
  @Test
  void testBoundSetDomainInFailsWhenGlbLeavesLub() {

    Store store = new Store();
    SetVar x =
        new SetVar(
            store, "x", new BoundSetDomain(new IntervalDomain(1, 1), new IntervalDomain(1, 4)));
    store.setLevel(1);

    boolean failed = false;
    try {
      // The new lub {2..3} does not contain the current glb {1}.
      x.domain.in(1, x, new IntervalDomain(), new IntervalDomain(2, 3));
    } catch (FailException _) {
      failed = true;
    }
    assertThat(failed).isTrue();
  }

  @Test
  void testBoundSetDomainInUpdatesCardinality() {

    Store store = new Store();
    SetVar x =
        new SetVar(
            store, "x", new BoundSetDomain(new IntervalDomain(1, 1), new IntervalDomain(1, 4)));
    store.setLevel(1);
    x.domain.in(1, x, new IntervalDomain(1, 2), new IntervalDomain(1, 3));

    assertThat(x.dom().card().eq(new IntervalDomain(2, 3))).isTrue();

    // At the same level: glb {1..2} already has the maximal cardinality 2, so x = {1..2}.
    x.domain.inCardinality(1, x, 2, 2);
    store.setLevel(2);
    SetVar y =
        new SetVar(
            store, "y", new BoundSetDomain(new IntervalDomain(5, 5), new IntervalDomain(5, 7)));
    y.domain.inCardinality(2, y, 2, 2);
    y.domain.in(2, y, new IntervalDomain(5, 6), new IntervalDomain(5, 7));

    assertThat(x.singleton()).isTrue();
    assertThat(y.singleton()).isTrue();
    assertThat(y.dom().glb().eq(new IntervalDomain(5, 6))).isTrue();
  }

  @Test
  void testElementSetVariableWakesOnGlbChange() {

    // index = 1, so value = a. Growing the glb of a must reach value; the constraint used to be
    // registered with IntDomain.ANY, which for a set variable is the LUB event only.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 1);
    SetVar a = new SetVar(store, "a", 1, 5);
    SetVar b = new SetVar(store, "b", 1, 5);
    SetVar value = new SetVar(store, "value", 1, 5);
    store.impose(new ElementSetVariable(index, new SetVar[] {a, b}, value));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    a.domain.inGlb(1, a, 3);

    assertThat(store.consistency()).isTrue();
    assertThat(value.dom().glb().contains(3)).isTrue();
  }

  @Test
  void testPartitionSetWakesOnCardinalityChange() {

    // Two sets of cardinality 1 cannot partition {1..4}. Only the cardinalities change, which
    // generates a CARDINALITY_EVENT that must reach constraints registered for ANY.
    Store store = new Store();
    SetVar x = new SetVar(store, "x", 1, 4);
    SetVar y = new SetVar(store, "y", 1, 4);
    IntVar card = new IntVar(store, "card", 0, 4);
    store.impose(new PartitionSet(new SetVar[] {x, y}, new IntervalDomain(1, 4)));
    store.impose(new CardAeqX(x, card));
    store.impose(new CardAeqX(y, card));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    card.domain.in(1, card, 1, 1);

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testAllDisjointIsBoundsConsistent() {

    // At every node of random dives, with backtracking, the lower and upper bounds of each set
    // are exactly the intersection and the union of the solutions, and a node fails exactly when
    // there is no solution.
    Random random = new Random(5);
    for (int trial = 0; trial < 1500; trial++) {
      Store store = new Store();
      int n = 2 + random.nextInt(3);
      SetVar[] s = new SetVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = randomSetVar(store, random, "s" + i, 6);
      }
      store.impose(new AllDisjoint(s));
      boolean consistent = store.consistency();
      assertAllDisjointBounds(s, consistent, "trial " + trial + " root");
      for (int step = 0; consistent && step < 6; step++) {
        if (step == 3 && store.level > 0) {
          // Back to an earlier node, so the next call starts from a stale assignment.
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
        SetVar x = s[random.nextInt(n)];
        IntDomain open = x.domain.lub().subtract(x.domain.glb());
        if (open.isEmpty()) {
          continue;
        }
        int[] values = open.toIntArray();
        int v = values[random.nextInt(values.length)];
        store.setLevel(store.level + 1);
        try {
          if (random.nextBoolean()) {
            x.domain.inGlb(store.level, x, v);
          } else {
            x.domain.inLubComplement(store.level, x, v);
          }
          consistent = store.consistency();
        } catch (FailException _) {
          consistent = false;
        }
        if (consistent) {
          assertAllDisjointBounds(s, true, "trial " + trial + " step " + step);
        }
      }
    }
  }

  @Test
  void testAllDisjointUsesCardinalities() {

    // Three sets of two elements in {1..6} cover it, so 6 must go to z, the only set that may
    // take it; pairwise disjointness alone does not see this.
    Store store = new Store();
    SetVar x = new SetVar(store, "x", new BoundSetDomain(new IntervalDomain(), dom(1, 2, 3, 4)));
    SetVar y = new SetVar(store, "y", new BoundSetDomain(new IntervalDomain(), dom(1, 2, 3, 4)));
    SetVar z = new SetVar(store, "z", new BoundSetDomain(new IntervalDomain(), dom(4, 5, 6)));
    for (SetVar v : new SetVar[] {x, y, z}) {
      v.domain.inCardinality(store.level, v, 2, 2);
    }
    store.impose(new AllDisjoint(new SetVar[] {x, y, z}));

    assertThat(store.consistency()).isTrue();
    assertThat(z.dom().glb().eq(dom(5, 6))).isTrue();
    assertThat(z.dom().lub().eq(dom(5, 6))).isTrue();
    assertThat(x.dom().lub().eq(dom(1, 2, 3, 4))).isTrue();
  }

  @Test
  void testAllDisjointReachesFixpoint() {

    Random random = new Random(6);
    int notAtFixpoint =
        countNotAtFixpoint(
            random,
            store -> {
              SetVar[] s = new SetVar[3];
              for (int i = 0; i < s.length; i++) {
                s[i] = randomSetVar(store, random, "s" + i, 5);
              }
              return new AllDisjoint(s);
            });

    assertThat(notAtFixpoint).isZero();
  }

  /** Compares the bounds of the sets with the union and intersection of all disjoint solutions. */
  private static void assertAllDisjointBounds(SetVar[] s, boolean consistent, String where) {
    int n = s.length;
    int[] union = new int[n];
    int[] inter = new int[n];
    Arrays.fill(inter, -1);
    int[] chosen = new int[n];
    boolean found = enumerateDisjoint(s, 0, 0, chosen, union, inter);
    String state = where + ": " + Arrays.toString(s);
    assertThat(consistent).as(state).isEqualTo(found);
    if (!found) {
      return;
    }
    for (int i = 0; i < n; i++) {
      assertThat(s[i].dom().lub().eq(maskToDomain(union[i]))).as(state + " lub of " + i).isTrue();
      assertThat(s[i].dom().glb().eq(maskToDomain(inter[i]))).as(state + " glb of " + i).isTrue();
    }
  }

  // Elements are 1..30; bit e - 1 of a mask stands for element e.
  private static boolean enumerateDisjoint(
      SetVar[] s, int i, int used, int[] chosen, int[] union, int[] inter) {
    if (i == s.length) {
      for (int j = 0; j < s.length; j++) {
        union[j] |= chosen[j];
        inter[j] &= chosen[j];
      }
      return true;
    }
    int glb = domainToMask(s[i].dom().glb());
    int lub = domainToMask(s[i].dom().lub());
    boolean found = false;
    for (int mask = lub; ; mask = (mask - 1) & lub) {
      if ((mask & glb) == glb
          && (mask & used) == 0
          && s[i].dom().card().contains(Integer.bitCount(mask))) {
        chosen[i] = mask;
        found |= enumerateDisjoint(s, i + 1, used | mask, chosen, union, inter);
      }
      if (mask == 0) {
        break;
      }
    }
    return found;
  }

  private static int domainToMask(IntDomain d) {
    int mask = 0;
    for (int v : d.toIntArray()) {
      mask |= 1 << (v - 1);
    }
    return mask;
  }

  private static IntDomain maskToDomain(int mask) {
    IntervalDomain d = new IntervalDomain();
    for (int e = 1; e <= 30; e++) {
      if ((mask & 1 << (e - 1)) != 0) {
        d.unionAdapt(e, e);
      }
    }
    return d;
  }

  @Test
  void testPartitionSetReachesFixpoint() {

    Random random = new Random(3);
    int notAtFixpoint =
        countNotAtFixpoint(
            random,
            store -> {
              SetVar[] s = new SetVar[3];
              for (int i = 0; i < s.length; i++) {
                s[i] = randomSetVar(store, random, "s" + i, 5);
              }
              return new PartitionSet(s, new IntervalDomain(1, 5));
            });

    assertThat(notAtFixpoint).isZero();
  }

  @Test
  void testChannelIntSetReachesFixpoint() {

    Random random = new Random(2);
    int notAtFixpoint =
        countNotAtFixpoint(
            random,
            store -> {
              int n = 4;
              IntVar[] x = new IntVar[n];
              SetVar[] s = new SetVar[n];
              for (int i = 0; i < n; i++) {
                IntDomain d = randomSet(random, 1, n, 0.6);
                if (d.isEmpty()) {
                  return null;
                }
                x[i] = new IntVar(store, "x" + i, d);
              }
              for (int i = 0; i < n; i++) {
                s[i] = randomSetVar(store, random, "s" + i, n);
              }
              return new ChannelIntSet(x, s, 1, 1);
            });

    assertThat(notAtFixpoint).isZero();
  }

  @Test
  void testElementSetPrunesValueWithSupportingIndexesOnly() {

    // Index 2 selects {5..6}, which does not fit into lub {1..4}; the bounds of value must be
    // computed from the remaining indexes 1 and 3 only.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    IntDomain[] list = {
      new IntervalDomain(1, 2), new IntervalDomain(5, 6), new IntervalDomain(1, 3)
    };
    SetVar value =
        new SetVar(
            store, "value", new BoundSetDomain(new IntervalDomain(1, 1), new IntervalDomain(1, 4)));
    store.impose(new ElementSet(index, list, value));

    assertThat(store.consistency()).isTrue();
    assertThat(index.dom().eq(dom(1, 3))).isTrue();
    assertThat(value.dom().glb().eq(new IntervalDomain(1, 2))).isTrue();
    assertThat(value.dom().lub().eq(new IntervalDomain(1, 3))).isTrue();
  }

  @Test
  void testElementSetReachesFixpoint() {

    Random random = new Random(1);
    int notAtFixpoint =
        countNotAtFixpoint(
            random,
            store -> {
              IntDomain[] list = new IntDomain[4];
              for (int i = 0; i < list.length; i++) {
                list[i] = randomSet(random, 1, 4, 0.5);
              }
              IntDomain indexDomain = randomSet(random, 1, 4, 0.5);
              if (indexDomain.isEmpty()) {
                return null;
              }
              IntVar index = new IntVar(store, "index", indexDomain);
              return new ElementSet(index, list, randomSetVar(store, random, "value", 4));
            });

    assertThat(notAtFixpoint).isZero();
  }

  /**
   * Imposes many random instances of a constraint and counts those for which a second call of
   * consistency() after store.consistency() still changes a domain or fails.
   */
  private int countNotAtFixpoint(Random random, Function<Store, Constraint> factory) {

    int notAtFixpoint = 0;
    for (int trial = 0; trial < 3000; trial++) {
      Store store = new Store();
      Constraint constraint = factory.apply(store);
      if (constraint == null) {
        continue;
      }
      store.impose(constraint);
      if (!store.consistency()) {
        continue;
      }
      String before = domains(constraint);
      store.setLevel(store.level + 1);
      String after;
      try {
        constraint.consistency(store);
        after = domains(constraint);
      } catch (FailException _) {
        after = "fail";
      }
      if (!after.equals(before)) {
        notAtFixpoint++;
      }
    }
    return notAtFixpoint;
  }

  @Test
  void testSumWeightedSetUsesTheWeightsOfTheGivenElements() {

    // The constructor ignored elements and gave weights[i] to the i-th element of a.lub(), so
    // elements {4, 1, 2} with weights {5, 0, 3} on lub {1..4} failed with an index out of bounds,
    // and elements listed in another order than the lub got the wrong weights. An element of the
    // lub without a weight (3 here) is not allowed in the set.
    assertSumWeightedSetMatchesBruteForce(
        dom(1, 2, 3, 4), new int[] {4, 1, 2}, new int[] {5, 0, 3});
    assertSumWeightedSetMatchesBruteForce(dom(1, 2, 3), new int[] {3, 1, 2}, new int[] {1, 4, 2});

    Random random = new Random(4);
    for (int trial = 0; trial < 100; trial++) {
      IntDomain lub = randomSet(random, 1, 5, 0.7);
      int[] elements = randomSet(random, 1, 6, 0.6).toIntArray();
      int[] weights = random.ints(elements.length, 0, 5).toArray();
      for (int i = elements.length - 1; i > 0; i--) {
        int j = random.nextInt(i + 1);
        int e = elements[i];
        elements[i] = elements[j];
        elements[j] = e;
      }
      assertSumWeightedSetMatchesBruteForce(lub, elements, weights);
    }
  }

  @Test
  void testSumWeightedSetRejectsNegativeWeights() {

    // The pruning assumes that adding an element never decreases the sum.
    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(new IntervalDomain(), dom(1, 2)));
    IntVar total = new IntVar(store, "total", -5, 5);

    assertThatThrownBy(() -> new SumWeightedSet(a, new int[] {1, 2}, new int[] {2, -1}, total))
        .isInstanceOf(IllegalArgumentException.class);
  }

  /**
   * Checks every assignment of the set (a subset of lub) and of the total: the constraint must
   * accept exactly the sets made of weighted elements whose weights add up to the total.
   */
  private static void assertSumWeightedSetMatchesBruteForce(
      IntDomain lub, int[] elements, int[] weights) {
    int[] lubValues = lub.toIntArray();
    int maxTotal = Arrays.stream(weights).sum() + 1;
    for (int mask = 0; mask < 1 << lubValues.length; mask++) {
      IntDomain set = new IntervalDomain();
      boolean allowed = true;
      int sum = 0;
      for (int i = 0; i < lubValues.length; i++) {
        if ((mask & 1 << i) != 0) {
          set.unionAdapt(lubValues[i], lubValues[i]);
          boolean weighted = false;
          for (int j = 0; j < elements.length; j++) {
            if (elements[j] == lubValues[i]) {
              sum += weights[j];
              weighted = true;
            }
          }
          allowed &= weighted;
        }
      }
      for (int t = 0; t <= maxTotal; t++) {
        Store store = new Store();
        SetVar a = new SetVar(store, "a", new BoundSetDomain(new IntervalDomain(), lub));
        IntVar total = new IntVar(store, "total", 0, maxTotal);
        store.impose(new SumWeightedSet(a, elements, weights, total));
        boolean accepted;
        try {
          a.domain.in(store.level, a, set, set);
          total.domain.in(store.level, total, t, t);
          accepted = store.consistency();
        } catch (FailException _) {
          accepted = false;
        }
        assertThat(accepted)
            .as(
                "lub %s, elements %s, weights %s, set %s, total %d",
                lub, Arrays.toString(elements), Arrays.toString(weights), set, t)
            .isEqualTo(allowed && sum == t);
      }
    }
  }

  private static String domains(Constraint constraint) {
    return Arrays.toString(constraint.arguments().stream().map(Var::toString).sorted().toArray());
  }

  private static SetVar randomSetVar(Store store, Random random, String name, int max) {
    IntDomain lub = randomSet(random, 1, max, 0.7);
    IntDomain glb = lub.intersect(randomSet(random, 1, max, 0.25));
    SetVar s = new SetVar(store, name, new BoundSetDomain(glb, lub));
    if (random.nextBoolean()) {
      int min = glb.getSize() + random.nextInt(lub.getSize() - glb.getSize() + 1);
      s.domain.inCardinality(store.level, s, min, min + random.nextInt(2));
    }
    return s;
  }

  @Test
  void testChannelBoolSetRejectsBadArguments() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar wide = new IntVar(store, "wide", -1, 2);

    // a repeated variable gave the solution s = {0} although b[0] = b[1]
    assertThatThrownBy(() -> new ChannelBoolSet(new IntVar[] {b, b}, s))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new ChannelBoolSet(new IntVar[] {wide, b}, s))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new ChannelBoolSet(new IntVar[] {b}, null))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testSetConstraintsRejectNullArguments() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 2);
    SetVar b = new SetVar(store, "b", 1, 2);
    IntVar x = new IntVar(store, "x", 0, 1);

    assertThatThrownBy(() -> new PartitionSet(new SetVar[] {a, b}, null))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new PartitionSet(new SetVar[] {a, null}, new IntervalDomain(1, 2)))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new ChannelIntSet(new IntVar[] {x, null}, new SetVar[] {a}))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new ChannelIntSet(new IntVar[] {x}, new SetVar[] {null}))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testAunionBeqCSatisfiedWhenGround() {
    // satisfied() compared the hull of the domains of a and b, whose glb is the intersection
    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(1), dom(1)));
    SetVar b = new SetVar(store, "b", new BoundSetDomain(dom(2), dom(2)));
    SetVar c = new SetVar(store, "c", new BoundSetDomain(dom(1, 2), dom(1, 2)));
    AunionBeqC union = new AunionBeqC(a, b, c);
    store.impose(union);

    assertThat(store.consistency()).isTrue();
    assertThat(union.satisfied()).isTrue();
  }

  @Test
  void testCardARespectsHolesInCardinality() {
    // only the bounds 0..2 of the cardinality {0, 2} were used, so a set of size 1 was accepted
    SetImposeGroundingHarness.check(
        "CardA {0, 2}",
        random ->
            new Case(
                new Spec[] {Spec.setVar(new int[0], new int[] {1, 2, 3})},
                (store, x) -> {
                  CardA c = new CardA((SetVar) x[0], dom(0, 2));
                  store.impose(c);
                  return c;
                },
                t -> t.s(0).size() == 0 || t.s(0).size() == 2,
                ""),
        1);

    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(1), dom(1)));
    store.impose(new CardA(a, dom(0, 2)));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testChannelBoolSetNotSatisfiedByElementOutsideRange() {
    // s = {0} has an element without a Boolean (the only index is -1 + 1 = 0, element -1)
    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 0);
    SetVar s = new SetVar(store, "s", new BoundSetDomain(dom(0), dom(0)));
    ChannelBoolSet channel = new ChannelBoolSet(new IntVar[] {b}, s, -1);
    store.impose(channel);

    assertThat(channel.satisfied()).isFalse();
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testChannelIntSetWithDifferentOffsets() {
    // x[k] stands for index k + offsetInt and s[l] for index l + offsetSet; the propagation mixed
    // up the two offsets and threw IllegalStateException or ArrayIndexOutOfBoundsException
    int ni = 2;
    int ns = 3;
    int offsetInt = 1;
    int offsetSet = 3;
    SetImposeGroundingHarness.check(
        "ChannelIntSet offsets",
        random -> {
          Spec[] vars = new Spec[ni + ns];
          for (int i = 0; i < ni; i++) {
            vars[i] = Spec.intVar(2, 3, 4, 5, 6);
          }
          for (int j = 0; j < ns; j++) {
            vars[ni + j] = Spec.setVar(new int[0], new int[] {0, 1, 2, 3});
          }
          return new Case(
              vars,
              (store, x) -> {
                ChannelIntSet c =
                    new ChannelIntSet(
                        Arrays.copyOf(x, ni, IntVar[].class),
                        Arrays.copyOfRange(x, ni, ni + ns, SetVar[].class),
                        offsetInt,
                        offsetSet);
                store.impose(c);
                return c;
              },
              t -> {
                for (int i = 0; i < ni; i++) {
                  if (t.i(i) < offsetSet || t.i(i) >= offsetSet + ns) {
                    return false;
                  }
                }
                for (int j = 0; j < ns; j++) {
                  Set<Integer> expected = new TreeSet<>();
                  for (int i = 0; i < ni; i++) {
                    if (t.i(i) == j + offsetSet) {
                      expected.add(i + offsetInt);
                    }
                  }
                  if (!expected.equals(t.s(ni + j))) {
                    return false;
                  }
                }
                return true;
              },
              "");
        },
        1);
  }

  @Test
  void testElementSetSatisfiedWithIndexOutOfRange() {
    // satisfied() indexed the list with an index outside 1..list.length
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 0, 0);
    SetVar value = new SetVar(store, "value", new BoundSetDomain(dom(1), dom(1)));
    ElementSet element = new ElementSet(index, new IntDomain[] {dom(1)}, value);
    store.impose(element);

    assertThat(element.satisfied()).isFalse();
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testSumWeightedSetSatisfiedWithElementWithoutWeight() {
    // satisfied() threw NullPointerException for an element of the set without a weight
    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(2), dom(2)));
    IntVar total = new IntVar(store, "total", 0, 0);
    SumWeightedSet sum = new SumWeightedSet(a, new int[] {1}, new int[] {1}, total);
    store.impose(sum);

    assertThat(sum.satisfied()).isFalse();
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testMatchReachesFixpoint() {
    // the general case completed the glb of a without checking the list against it, so the search
    // accepted a = {-1, 2, 3} with list [-1, 3, 2]; there is no solution
    SetImposeGroundingHarness.check(
        "Match",
        random ->
            new Case(
                new Spec[] {
                  Spec.setVar(new int[0], new int[] {-1, 0, 2, 3, 4}),
                  Spec.intVar(-1, 1, 4),
                  Spec.intVar(1, 3, 4),
                  Spec.intVar(0, 1, 2)
                },
                (store, x) -> {
                  Match c = new Match((SetVar) x[0], Arrays.copyOfRange(x, 1, 4, IntVar[].class));
                  store.impose(c);
                  return c;
                },
                t -> {
                  int[] e = t.elements(0);
                  return e.length == 3 && e[0] == t.i(1) && e[1] == t.i(2) && e[2] == t.i(3);
                },
                ""),
        1);
  }

  private static IntDomain randomSet(Random random, int min, int max, double probability) {
    IntervalDomain d = new IntervalDomain();
    for (int v = min; v <= max; v++) {
      if (random.nextDouble() < probability) {
        d.unionAdapt(v, v);
      }
    }
    return d;
  }

  private static IntDomain dom(int... values) {
    IntervalDomain d = new IntervalDomain();
    for (int v : values) {
      d.unionAdapt(v, v);
    }
    return d;
  }

  @Test
  void testLexOrderKeepsSetsThatMayStopBeforeALargerElement() {

    // a in [{1}..{1, 3}] can be {1}, a prefix of b = {1, 2}, so a <= b and a < b hold; the
    // constraints failed because 3, an element that a need not contain, is larger than 2.
    for (boolean strict : new boolean[] {false, true}) {
      Store store = new Store();
      SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(1), dom(1, 3)));
      SetVar b = new SetVar(store, "b", new BoundSetDomain(dom(1, 2), dom(1, 2)));
      store.impose(strict ? new AltB(a, b) : new AleB(a, b));
      assertThat(store.consistency()).as(strict ? "AltB" : "AleB").isTrue();
      assertThat(a.domain.lub().contains(1)).isTrue();
    }
  }

  @Test
  void testLexOrderMatchesBruteForce() {

    // Propagation must keep every pair of sets in the domains that is ordered, and must fail on
    // fixed sets that are not ordered.
    Random random = new Random(5);
    for (int trial = 0; trial < 3000; trial++) {
      boolean strict = random.nextBoolean();
      Store store = new Store();
      SetVar a = randomSetVar(store, random, "a", 4);
      SetVar b = randomSetVar(store, random, "b", 4);
      store.impose(strict ? new AltB(a, b) : new AleB(a, b));
      boolean consistent = store.consistency();
      String context = (strict ? "AltB " : "AleB ") + a + " " + b;
      for (IntDomain x : subsets(a)) {
        for (IntDomain y : subsets(b)) {
          int order = lexCompare(x.toIntArray(), y.toIntArray());
          if (strict ? order < 0 : order <= 0) {
            assertThat(consistent).as("solution %s, %s removed: %s", x, y, context).isTrue();
            assertThat(inDomain(a, x) && inDomain(b, y))
                .as("solution %s, %s removed: %s", x, y, context)
                .isTrue();
          }
        }
      }
    }
    for (int[] x : allSubsets(3)) {
      for (int[] y : allSubsets(3)) {
        for (boolean strict : new boolean[] {false, true}) {
          Store store = new Store();
          SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(x), dom(x)));
          SetVar b = new SetVar(store, "b", new BoundSetDomain(dom(y), dom(y)));
          store.impose(strict ? new AltB(a, b) : new AleB(a, b));
          int order = lexCompare(x, y);
          assertThat(store.consistency())
              .as("%s %s %s", Arrays.toString(x), strict ? "<" : "<=", Arrays.toString(y))
              .isEqualTo(strict ? order < 0 : order <= 0);
        }
      }
    }
  }

  @Test
  void testLexOrderPrunesEveryElementWithoutSupport() {

    // AleB and AltB enforce bounds consistency: after propagation every element of a lub that is
    // not in the glb belongs to some ordered pair and is missing from another, and with a
    // restricted cardinality both cardinality bounds are reached by ordered pairs. The old
    // propagator only removed the elements of lub(b) below min(lub(a)).
    Random random = new Random(11);
    for (int trial = 0; trial < 3000; trial++) {
      boolean strict = random.nextBoolean();
      Store store = new Store();
      SetVar a = randomSetVar(store, random, "a", 5);
      SetVar b = randomSetVar(store, random, "b", 5);
      String before = (strict ? "AltB " : "AleB ") + a + " " + b;
      boolean cardA = restrictsCardinality(a);
      boolean cardB = restrictsCardinality(b);
      store.impose(strict ? new AltB(a, b) : new AleB(a, b));
      if (!store.consistency()) {
        continue;
      }
      List<IntDomain[]> solutions = new ArrayList<>();
      for (IntDomain x : subsets(a)) {
        for (IntDomain y : subsets(b)) {
          int order = lexCompare(x.toIntArray(), y.toIntArray());
          if (strict ? order < 0 : order <= 0) {
            solutions.add(new IntDomain[] {x, y});
          }
        }
      }
      String context = before + " -> " + a + " " + b;
      assertThat(solutions).as("consistent without a solution: %s", context).isNotEmpty();
      SetVar[] vars = {a, b};
      for (int k = 0; k < 2; k++) {
        SetVar s = vars[k];
        int index = k;
        for (int v : s.domain.lub().subtract(s.domain.glb()).toIntArray()) {
          assertThat(solutions.stream().anyMatch(p -> p[index].contains(v)))
              .as("%d kept in %s: %s", v, s.id(), context)
              .isTrue();
          assertThat(solutions.stream().anyMatch(p -> !p[index].contains(v)))
              .as("%d kept out of the glb of %s: %s", v, s.id(), context)
              .isTrue();
        }
        if (k == 0 ? cardA : cardB) {
          for (int c : new int[] {s.domain.card().min(), s.domain.card().max()}) {
            assertThat(solutions.stream().anyMatch(p -> p[index].getSize() == c))
                .as("cardinality %d of %s: %s", c, s.id(), context)
                .isTrue();
          }
        }
      }
    }
  }

  private static boolean restrictsCardinality(SetVar s) {
    return s.domain.card().min() > s.domain.glb().getSize()
        || s.domain.card().max() < s.domain.lub().getSize();
  }

  /** Compares two sorted sets in the lexicographic order of their elements; a prefix is smaller. */
  private static int lexCompare(int[] x, int[] y) {
    for (int i = 0; i < Math.min(x.length, y.length); i++) {
      if (x[i] != y[i]) {
        return Integer.compare(x[i], y[i]);
      }
    }
    return Integer.compare(x.length, y.length);
  }

  private static boolean inDomain(SetVar s, IntDomain set) {
    return set.contains(s.domain.glb())
        && s.domain.lub().contains(set)
        && s.domain.card().contains(set.getSize());
  }

  /** The sets between the glb and the lub of a set variable with a cardinality in its domain. */
  private static List<IntDomain> subsets(SetVar s) {
    int[] lub = s.domain.lub().toIntArray();
    List<IntDomain> result = new ArrayList<>();
    for (int mask = 0; mask < 1 << lub.length; mask++) {
      IntDomain set = new IntervalDomain();
      for (int i = 0; i < lub.length; i++) {
        if ((mask & 1 << i) != 0) {
          set.unionAdapt(lub[i], lub[i]);
        }
      }
      if (set.contains(s.domain.glb()) && s.domain.card().contains(set.getSize())) {
        result.add(set);
      }
    }
    return result;
  }

  private static List<int[]> allSubsets(int max) {
    List<int[]> result = new ArrayList<>();
    for (int mask = 0; mask < 1 << max; mask++) {
      int m = mask;
      result.add(IntStream.rangeClosed(1, max).filter(v -> (m & 1 << v - 1) != 0).toArray());
    }
    return result;
  }

  /**
   * Under LCG, an intersection whose result reaches its maximum cardinality: what the result's
   * domain derives from it (the other elements out) is explained by the intersection, from the
   * cardinality bound and the element in. It was the generic reason.
   */
  @Test
  void intersectionExplainsWhatTheCardinalityDerives() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 3);
    SetVar b = new SetVar(store, "b", 1, 3);
    SetVar c = new SetVar(store, "c", 1, 3);
    AintersectBeqC intersect = new AintersectBeqC(a, b, c);
    store.impose(intersect);
    for (SetVar s : new SetVar[] {a, b, c}) {
      store.impose(new SetMirror(s));
    }
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c.domain.inCardinality(store.level, c, 0, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.inGlb(store.level, a, new IntervalDomain(1, 1));
    b.domain.inGlb(store.level, b, new IntervalDomain(1, 1));
    assertThat(store.consistency()).isTrue();
    assertThat(c.domain.lub().contains(2)).isFalse();
    IntVar has2 = c.lcgMirror().member(2);
    int entry = trail.lastEntry(has2, trail.size());
    assertThat(trail.reason(entry)).isSameAs(intersect);
    EntryList reason = new EntryList();
    assertThat(intersect.explain(trail, entry, reason)).isTrue();
    IntVar[] cMirror = c.lcgMirror().mirrorVariables();
    assertThat(reasonVariables(trail, reason))
        .containsExactlyInAnyOrder(cMirror[cMirror.length - 1], c.lcgMirror().member(1));
    trail.detach();
  }

  /**
   * Under LCG, set_card fixes a set once its cardinality variable reaches the elements left: the
   * memberships are explained by that bound and the elements out, and the bound of the variable by
   * the set's cardinality. CardAeqX had no explanations of its own.
   */
  @Test
  void cardinalityEqualityHasItsOwnReasons() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 4);
    IntVar k = new IntVar(store, "k", 0, 4);
    CardAeqX card = new CardAeqX(a, k);
    store.impose(card);
    store.impose(new SetMirror(a));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    k.domain.inMin(store.level, k, 3);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    a.domain.inLub(store.level, a, new IntervalDomain(1, 3));
    assertThat(store.consistency()).isTrue();
    assertThat(a.domain.glb().contains(1)).isTrue();
    EntryList reason = new EntryList();
    int explained = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == card) {
        reason.clear();
        assertThat(card.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        explained++;
      }
    }
    assertThat(explained).isPositive();
    trail.detach();
  }

  /**
   * Under LCG, array_set_element with the index narrowed to sets that all hold an element: the
   * membership is explained by the excluded indexes, and an index whose set holds an element out of
   * the value by that element. ElementSet had no explanations of its own.
   */
  @Test
  void elementSetHasItsOwnReasons() {
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    SetVar value = new SetVar(store, "value", 1, 4);
    IntDomain[] sets = {
      new IntervalDomain(1, 2), new IntervalDomain(1, 3), new IntervalDomain(3, 4)
    };
    ElementSet element = new ElementSet(index, sets, value);
    store.impose(element);
    store.impose(new SetMirror(value));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    value.domain.inLub(store.level, value, new IntervalDomain(1, 3));
    assertThat(store.consistency()).isTrue();
    assertThat(index.domain.contains(3)).isFalse();
    assertThat(value.domain.glb().contains(1)).isTrue();
    EntryList reason = new EntryList();
    int explained = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == element) {
        reason.clear();
        assertThat(element.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        explained++;
      }
    }
    assertThat(explained).isGreaterThanOrEqualTo(2);
    trail.detach();
  }

  @Test
  void elementSetVariableHasItsOwnReasons() {
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    SetVar s1 = new SetVar(store, "s1", 1, 3);
    SetVar s2 = new SetVar(store, "s2", 1, 3);
    // a fixed set has no mirror
    SetVar s3 =
        new SetVar(
            store, "s3", new BoundSetDomain(new IntervalDomain(4, 4), new IntervalDomain(4, 4)));
    SetVar value = new SetVar(store, "value", 1, 3);
    ElementSetVariable element = new ElementSetVariable(index, new SetVar[] {s1, s2, s3}, value);
    store.impose(element);
    for (SetVar s : new SetVar[] {s1, s2, value}) {
      store.impose(new SetMirror(s));
    }
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    s1.domain.inGlb(store.level, s1, 1);
    value.domain.inLubComplement(store.level, value, 1);
    s2.domain.inGlb(store.level, s2, 2);
    assertThat(store.consistency()).isTrue();
    // index 1 disagrees on element 1, so index is 2 and value gets element 2 of s2
    assertThat(index.singleton(2)).isTrue();
    assertThat(value.domain.glb().contains(2)).isTrue();
    EntryList reason = new EntryList();
    int explained = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == element) {
        reason.clear();
        assertThat(element.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        if (trail.variable(e) == index && trail.kind(e) == AtomicTrail.NE) {
          assertThat(reasonVariables(trail, reason))
              .containsExactlyInAnyOrder(s1.lcgMirror().member(1), value.lcgMirror().member(1));
        }
        explained++;
      }
    }
    assertThat(explained).isGreaterThanOrEqualTo(2);
    trail.detach();
  }

  @Test
  void reifiedMembershipsHaveTheirOwnReasons() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 3);
    SetVar a = new SetVar(store, "a", 1, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar y = new IntVar(store, "y", 1, 4);
    IntVar c = new IntVar(store, "c", 0, 1);
    Reified inSet = new Reified(new XinA(x, a), b);
    Reified inValues = new Reified(new In(y, new IntervalDomain(1, 1).union(3)), c);
    store.impose(inSet);
    store.impose(inValues);
    store.impose(new SetMirror(a));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    a.domain.inLubComplement(store.level, a, 2);
    y.domain.inComplement(store.level, y, 1);
    y.domain.inComplement(store.level, y, 3);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, 1, 1);
    assertThat(store.consistency()).isTrue();
    // x in a: x is not 2 and a has 1; y misses both values of {1, 3}, so c is 0
    assertThat(x.domain.contains(2)).isFalse();
    assertThat(a.domain.glb().contains(1)).isTrue();
    assertThat(c.singleton(0)).isTrue();
    EntryList reason = new EntryList();
    int explained = 0;
    for (int e = 0; e < trail.size(); e++) {
      Constraint r = trail.reason(e);
      if (r == inSet || r == inValues) {
        reason.clear();
        assertThat(((Reified) r).explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        if (trail.variable(e) == c) {
          assertThat(reasonVariables(trail, reason)).containsExactly(y);
        }
        explained++;
      }
    }
    assertThat(explained).isGreaterThanOrEqualTo(3);
    trail.detach();
  }

  /**
   * Under LCG, a reified set_in whose element fills a set of cardinality at most 1: the other
   * elements leave the set and its cardinality rises to 1 inside the reification's propagation.
   * Those atoms are explained by the set's cardinality and memberships. They were the generic
   * reason (vaccine, 29 % of the Reified reasons).
   */
  @Test
  void reifiedMembershipExplainsWhatTheCardinalityDerives() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    Reified in = new Reified(new EinA(2, a), b);
    store.impose(in);
    store.impose(new SetMirror(a));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    a.domain.inCardinality(store.level, a, 0, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(a.singleton()).isTrue();
    IntVar[] mirror = a.lcgMirror().mirrorVariables();
    EntryList reason = new EntryList();
    List<IntVar> explained = new ArrayList<>();
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == in) {
        reason.clear();
        assertThat(in.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        explained.add(trail.variable(e));
      }
    }
    assertThat(explained)
        .contains(a.lcgMirror().member(1), a.lcgMirror().member(3), mirror[mirror.length - 1]);
    trail.detach();
  }

  /** ChannelBoolSet sets the Boolean of an element that leaves the set's least upper bound to 0. */
  @Test
  void channelBoolSetPrunesTheBooleanOfAnElementOut() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", 1, 3);
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    store.impose(new ChannelBoolSet(b, s, 1));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    s.domain.inLub(store.level, s, new IntervalDomain(1, 2));
    assertThat(store.consistency()).isTrue();
    assertThat(b[2].max()).isZero();
    assertThat(b[0].dom().getSize()).isEqualTo(2);
  }

  /**
   * Under LCG ChannelBoolSet explains its atoms by the Boolean or the membership of the same
   * element, and by the set's cardinality: with card(s) at most 1 and b[0] = 1, element 0 fills s,
   * so 1 and 2 are out and their Booleans 0. These reasons were generic (gt-sort, 51 % of all
   * reasons).
   */
  @Test
  void channelBoolSetExplainsItsAtoms() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", 0, 2);
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    ChannelBoolSet channel = new ChannelBoolSet(b, s);
    store.impose(channel);
    store.impose(new SetMirror(s));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    s.domain.inCardinality(store.level, s, 0, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    b[0].domain.in(store.level, b[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(b[1].max()).isZero();
    assertThat(b[2].max()).isZero();
    EntryList reason = new EntryList();
    List<IntVar> explained = new ArrayList<>();
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) == channel) {
        reason.clear();
        assertThat(channel.explain(trail, e, reason)).as(trail.atomString(e)).isTrue();
        explained.add(trail.variable(e));
        if (trail.variable(e) == b[1]) {
          assertThat(reasonVariables(trail, reason)).containsExactly(s.lcgMirror().member(1));
        }
      }
    }
    assertThat(explained).contains(b[1], b[2], s.lcgMirror().member(0));
    trail.detach();
  }

  /** ChannelBoolSet explains a failure by the Boolean and the membership of the same element. */
  @Test
  void channelBoolSetExplainsAFailure() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", 0, 2);
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    ChannelBoolSet channel = new ChannelBoolSet(b, s);
    store.impose(channel);
    store.impose(new SetMirror(s));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    IntVar member = s.lcgMirror().member(1);
    member.domain.in(store.level, member, 0, 0);
    b[1].domain.in(store.level, b[1], 1, 1);
    EntryList reason = new EntryList();
    assertThat(channel.explainFailure(trail, reason)).isTrue();
    assertThat(reasonVariables(trail, reason)).containsExactlyInAnyOrder(member, b[1]);
    trail.detach();
  }

  /**
   * CardAeqX read the cardinality variable before narrowing it: s in {3}..{0, 2, 3} with 2 in s and
   * x in {0, 1, 3, 4} leaves x = 3 through its hole, so s takes its whole lub, but s kept 0 open
   * with cardinality 2..3.
   */
  @Test
  void cardAeqXFollowsAHoleOfTheCardinality() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", new BoundSetDomain(dom(3), dom(0, 2, 3)));
    IntVar x = new IntVar(store, "x", dom(0, 1, 3, 4));
    store.impose(new CardAeqX(s, x));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    s.domain.inGlb(1, s, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(x.value()).isEqualTo(3);
    assertThat(s.domain.glb().getSize()).isEqualTo(3);
  }

  /** Match: the list is increasing, so x2 = 0 leaves x1 = -1 and puts -1 in s. */
  @Test
  void matchKeepsTheListIncreasing() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", new BoundSetDomain(dom(0), dom(-1, 0, 1, 2)));
    IntVar x1 = new IntVar(store, "x1", dom(-1, 0));
    IntVar x2 = new IntVar(store, "x2", 0, 0);
    IntVar x3 = new IntVar(store, "x3", 1, 2);
    store.impose(new Match(s, new IntVar[] {x1, x2, x3}));
    assertThat(store.consistency()).isTrue();
    assertThat(x1.value()).isEqualTo(-1);
    assertThat(s.dom().glb().contains(-1)).isTrue();
  }

  /** Match: 2 is in s and only x3 can take it. */
  @Test
  void matchGivesAGlbElementToTheOnlyVariableThatCanTakeIt() {
    Store store = new Store();
    SetVar s = new SetVar(store, "s", new BoundSetDomain(dom(2), dom(-1, 0, 1, 2, 4)));
    IntVar x1 = new IntVar(store, "x1", -1, 1);
    IntVar x2 = new IntVar(store, "x2", dom(0, 1, 4));
    IntVar x3 = new IntVar(store, "x3", dom(1, 2, 4));
    store.impose(new Match(s, new IntVar[] {x1, x2, x3}));
    assertThat(store.consistency()).isTrue();
    assertThat(x3.value()).isEqualTo(2);
    assertThat(s.dom().lub().contains(4)).isFalse();
  }

  /** AdiffBeqC: an element of a that c = a \ b cannot hold must be in b. */
  @Test
  void adiffBeqCPutsInBWhatCCannotHold() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(2), dom(2)));
    SetVar b = new SetVar(store, "b", new BoundSetDomain(dom(), dom(1, 2)));
    SetVar c = new SetVar(store, "c", new BoundSetDomain(dom(), dom()));
    store.impose(new AdiffBeqC(a, b, c));
    assertThat(store.consistency()).isTrue();
    assertThat(b.domain.glb().contains(2)).isTrue();
  }

  private static List<IntVar> reasonVariables(AtomicTrail trail, EntryList reason) {
    List<IntVar> vars = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      if (!vars.contains(trail.variable(reason.get(k)))) {
        vars.add(trail.variable(reason.get(k)));
      }
    }
    return vars;
  }

  /** A change of both bounds of a set (event BOUND) wakes a constraint watching the glb or lub. */
  @Test
  void boundEventOfASetWakesGlbAndLubSubscribers() {
    for (int event : new int[] {SetDomain.GLB_EVENT, SetDomain.LUB_EVENT}) {
      Store store = new Store();
      SetVar a = new SetVar(store, "a", new BoundSetDomain(dom(), dom(1, 2, 3, 4, 5)));
      int[] calls = {0};
      Constraint watcher =
          new Constraint() {
            {
              setScope(a);
            }

            @Override
            public void consistency(Store s) {
              calls[0]++;
            }

            @Override
            public int getDefaultConsistencyPruningEvent() {
              return event;
            }
          };
      store.impose(watcher);
      assertThat(store.consistency()).isTrue();
      int before = calls[0];
      store.setLevel(1);
      // the glb gains 1 and the lub loses 5 at once
      a.domain.in(1, a, dom(1), dom(1, 2, 3, 4));
      assertThat(store.consistency()).isTrue();
      assertThat(calls[0]).as("event " + event).isGreaterThan(before);
    }
  }

  private static SetVar setVar(Store store, String name, int[] glb, int[] lub) {
    return new SetVar(store, name, new BoundSetDomain(dom(glb), dom(lub)));
  }

  private static void propagateAtNextLevel(Store store, Runnable decision) {
    store.setLevel(store.level + 1);
    decision.run();
    assertThat(store.consistency()).isTrue();
  }

  /** XeqA: the element of the glb of a is the value of x, as a fresh store finds. */
  @Test
  void xeqAFixesXToTheElementOfTheGlb() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", dom(1, 2, 4));
    SetVar a = setVar(store, "a", new int[] {2}, new int[] {1, 2});
    store.impose(new XeqA(x, a));
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(2)).isTrue();
    assertThat(a.domain.singleton(dom(2))).isTrue();
  }

  /**
   * Not(XinA): x loses the elements of the glb of a, and then the value it is left with is out of
   * a.
   */
  @Test
  void notXinARemovesTheLastValueOfXFromA() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", dom(1, 5));
    SetVar a = setVar(store, "a", new int[] {5}, new int[] {1, 5});
    store.impose(new Not(new XinA(x, a)));
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(1)).isTrue();
    assertThat(a.domain.singleton(dom(5))).isTrue();
  }

  /**
   * Reified(AltB) with b = 0 (rewritten to the negation) is woken by a change of the glb: 1 in a
   * leaves b no value but the empty set before a.
   */
  @Test
  void reifiedAltBIsWokenByGlbEventsWhenFalse() {
    Store store = new Store();
    SetVar a = setVar(store, "a", new int[] {}, new int[] {1, 4});
    SetVar b = setVar(store, "b", new int[] {}, new int[] {4});
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Reified(new AltB(a, b), r));
    assertThat(store.consistency()).isTrue();
    propagateAtNextLevel(store, () -> r.domain.in(store.level, r, 0, 0));
    propagateAtNextLevel(store, () -> a.domain.inGlb(store.level, a, 1));
    assertThat(b.domain.singleton(dom())).isTrue();
  }

  /** Reified(AeqS) with b = 0 is woken by a change of the lub before a is ground. */
  @Test
  void reifiedAeqSIsWokenByLubEventsWhenFalse() {
    Store store = new Store();
    SetVar a = setVar(store, "a", new int[] {}, new int[] {1, 5});
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Reified(new AeqS(a, dom(5)), r));
    assertThat(store.consistency()).isTrue();
    propagateAtNextLevel(store, () -> r.domain.in(store.level, r, 0, 0));
    propagateAtNextLevel(store, () -> a.domain.inLubComplement(store.level, a, 1));
    assertThat(a.domain.singleton(dom())).isTrue();
  }

  /** SumWeightedSet prunes a again once the bounds of the total weight have narrowed. */
  @Test
  void sumWeightedSetPrunesAgainAfterNarrowingTheTotal() {
    Store store = new Store();
    SetVar a = setVar(store, "a", new int[] {}, new int[] {-1, 0});
    IntVar total = new IntVar(store, "total", dom(0, 7, 9, 10));
    store.impose(new SumWeightedSet(a, new int[] {0, 3}, new int[] {3, 1}, total));
    assertThat(store.consistency()).isTrue();
    assertThat(total.singleton(0)).isTrue();
    assertThat(a.domain.singleton(dom())).isTrue();
  }

  /** AinB: a cardinality that fixes b prunes the lub of a again. */
  @Test
  void ainBPrunesAgainWhenTheCardinalityFixesB() {
    Store store = new Store();
    SetVar a = setVar(store, "a", new int[] {}, new int[] {1, 2, 3, 5});
    SetVar b = setVar(store, "b", new int[] {3}, new int[] {2, 3, 5});
    store.impose(new AinB(a, b));
    assertThat(store.consistency()).isTrue();
    propagateAtNextLevel(store, () -> b.domain.inCardinality(store.level, b, 0, 2));
    propagateAtNextLevel(store, () -> a.domain.inGlb(store.level, a, 2));
    assertThat(b.domain.singleton(dom(2, 3))).isTrue();
    assertThat(a.domain.lub().contains(5)).isFalse();
  }

  /** AdisjointB: a cardinality that fixes b prunes a again. */
  @Test
  void adisjointBPrunesAgainWhenTheCardinalityFixesB() {
    Store store = new Store();
    SetVar a = setVar(store, "a", new int[] {}, new int[] {1, 5});
    SetVar b = setVar(store, "b", new int[] {}, new int[] {1, 4, 5});
    store.impose(new AdisjointB(a, b));
    assertThat(store.consistency()).isTrue();
    propagateAtNextLevel(store, () -> b.domain.inCardinality(store.level, b, 2, 3));
    propagateAtNextLevel(store, () -> a.domain.inGlb(store.level, a, 1));
    assertThat(b.domain.singleton(dom(4, 5))).isTrue();
    assertThat(a.domain.singleton(dom(1))).isTrue();
  }

  /** ElementSetVariable: a value fixed by its cardinality excludes more positions of the index. */
  @Test
  void elementSetVariablePrunesTheIndexAgainAfterFixingTheValue() {
    Store store = new Store();
    IntVar index = new IntVar(store, "index", dom(2, 4));
    SetVar[] list = {
      setVar(store, "s1", new int[] {3}, new int[] {3}),
      setVar(store, "s2", new int[] {}, new int[] {}),
      setVar(store, "s3", new int[] {}, new int[] {})
    };
    SetVar value = new SetVar(store, "value", new BoundSetDomain(dom(), dom(1, 2, 3), dom(1, 3)));
    store.impose(new ElementSetVariable(index, list, value, 1));
    assertThat(store.consistency()).isTrue();
    assertThat(value.domain.singleton(dom(3))).isTrue();
    assertThat(index.singleton(2)).isTrue();
  }

  /**
   * Match collected the values of its list in a copy of the first list domain, a SmallDenseDomain
   * for 1..5, which cannot hold 100..200: the propagation threw IllegalArgumentException.
   */
  @Test
  void matchCollectsListValuesFarFromTheFirstDomain() {
    Store store = new Store();
    SetVar a =
        new SetVar(
            store, "a", new BoundSetDomain(new IntervalDomain(), new IntervalDomain(1, 200)));
    IntVar x = new IntVar(store, "x", 1, 5);
    IntVar y = new IntVar(store, "y", 100, 200);
    store.impose(new Match(a, new IntVar[] {x, y}));
    assertThat(store.consistency()).isTrue();
    assertThat(a.domain.lub().eq(new IntervalDomain(1, 5).union(100, 200))).isTrue();
  }

  /** BoundSetDomain.subtract(int) dropped the results of IntDomain.subtract and removed nothing. */
  @Test
  void boundSetDomainSubtractsAnElement() {
    BoundSetDomain d = new BoundSetDomain(dom(1), new IntervalDomain(1, 5));
    SetDomain glbElement = d.subtract(1);
    SetDomain lubElement = d.subtract(4);
    assertThat(glbElement.glb().isEmpty()).isTrue();
    assertThat(glbElement.lub().eq(new IntervalDomain(2, 5))).isTrue();
    assertThat(lubElement.glb().eq(dom(1))).isTrue();
    assertThat(lubElement.lub().eq(dom(1, 2, 3, 5))).isTrue();
    assertThat(d.lub().eq(new IntervalDomain(1, 5))).isTrue();
  }

  /**
   * BoundSetDomain.inCardinality with min > max left the invalid cardinality 3..2 instead of
   * failing.
   */
  @Test
  void boundSetDomainFailsOnAnEmptyCardinalityRange() {
    for (boolean sameLevel : new boolean[] {false, true}) {
      Store store = new Store();
      SetVar a = new SetVar(store, "a", 1, 5);
      store.setLevel(1);
      if (sameLevel) {
        a.domain.inCardinality(1, a, 0, 4);
      }
      assertThatThrownBy(() -> a.domain.inCardinality(1, a, 3, 2))
          .isInstanceOf(FailException.class);
    }
  }

  /**
   * A mirror made under a decision that fixed its set stayed attached to the set after the decision
   * was undone, with the cardinality of that level: the empty set then failed.
   */
  @Test
  void setMirrorMadeUnderADecisionLeavesTheSetWhenTheDecisionIsUndone() {
    Store store = new Store();
    SetVar s =
        new SetVar(store, "s", new BoundSetDomain(new IntervalDomain(), new IntervalDomain(3, 5)));
    store.setLevel(1);
    s.domain.in(1, s, new IntervalDomain(3, 3), new IntervalDomain(3, 3));
    store.impose(new SetMirror(s));
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    s.domain.in(1, s, new IntervalDomain(), new IntervalDomain());
    assertThat(store.consistency()).isTrue();
    assertThat(s.singleton()).isTrue();
  }

  /**
   * A constraint removed from a set variable and imposed again was not attached to it again while
   * another constraint stayed on the variable: the removed one was still in the variable's array,
   * past the constraints to evaluate, and counted as imposed, so later changes of the set did not
   * wake it and the empty set was accepted with the total weight 2.
   */
  @Test
  void setConstraintImposedAgainAfterItsRemovalIsWokenByTheSet() {
    Store store = new Store();
    SetVar a =
        new SetVar(store, "a", new BoundSetDomain(new IntervalDomain(), new IntervalDomain(1, 3)));
    IntVar total = new IntVar(store, "total", 2, 3);
    total.addDom(6, 6);
    total.addDom(10, 10);
    SumWeightedSet sum = new SumWeightedSet(a, new int[] {2, 1}, new int[] {2, 2}, total);
    store.impose(sum);
    store.impose(new CardA(a, 0, 1));
    assertThat(store.consistency()).isTrue();
    assertThat(total.value()).isEqualTo(2);
    sum.removeConstraint();
    store.clearEntailed(sum);
    sum.impose(store);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    a.domain.in(1, a, new IntervalDomain(), new IntervalDomain());
    assertThat(store.consistency()).isFalse();
  }

  /**
   * A search constraint removed from a set variable and put on it again was not attached: the
   * removed one stayed in the variable's list past the constraints to evaluate and counted as
   * attached, so 1 in a was accepted with b = {1} under a disjoint from b.
   */
  @Test
  void searchConstraintPutAgainAfterItsRemovalIsWokenByTheSet() {
    for (boolean backtrack : new boolean[] {false, true}) {
      Store store = new Store();
      SetVar a = new SetVar(store, "a", 1, 3);
      SetVar b =
          new SetVar(
              store, "b", new BoundSetDomain(new IntervalDomain(1, 1), new IntervalDomain(1, 1)));
      AdisjointB c = new AdisjointB(a, b);
      store.setLevel(1);
      if (backtrack) {
        a.domain.inLubComplement(1, a, 3);
        store.setLevel(2);
        a.domain.inLubComplement(2, a, 2);
        a.putSearchConstraint(c);
        store.removeLevel(2);
        store.setLevel(1);
      } else {
        a.putSearchConstraint(c);
        a.removeConstraint(c);
      }
      a.putSearchConstraint(c);
      a.domain.inGlb(1, a, 1);
      assertThat(store.consistency()).as("backtrack " + backtrack).isFalse();
    }
  }

  /**
   * A search constraint put on a domain of a deeper level that shared its list with the domain
   * below grew that list in place, and a removal then swapped the new constraint into the part the
   * domain below evaluates: after the backtrack a disjoint from b was detached.
   */
  @Test
  void searchConstraintsOfTheLevelBelowSurviveAPutAndARemovalAbove() {
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 3);
    SetVar b =
        new SetVar(
            store, "b", new BoundSetDomain(new IntervalDomain(1, 1), new IntervalDomain(1, 1)));
    SetVar c = new SetVar(store, "c", 5, 6);
    AdisjointB first = new AdisjointB(a, b);
    AdisjointB second = new AdisjointB(a, c);
    store.setLevel(1);
    a.putSearchConstraint(first);
    store.setLevel(2);
    a.domain.inLubComplement(2, a, 3);
    a.putSearchConstraint(second);
    a.removeConstraint(first);
    store.removeLevel(2);
    store.setLevel(1);
    a.domain.inGlb(1, a, 1);
    assertThat(store.consistency()).isFalse();
  }

  /**
   * A set variable kept a constraint attached on the GLB, LUB or CARDINALITY event after its
   * removal, since the removal only looked at the GROUND, BOUND and ANY events: a in b, removed at
   * the root, still put 3 in b once a became {3}.
   */
  @Test
  void setConstraintRemovedFromAGlbLubOrCardinalityEventIsDetached() {
    for (int event :
        new int[] {SetDomain.GLB_EVENT, SetDomain.LUB_EVENT, SetDomain.CARDINALITY_EVENT}) {
      Store store = new Store();
      SetVar a = new SetVar(store, "a", 1, 5);
      SetVar b = new SetVar(store, "b", 1, 5);
      AinB c = new AinB(a, b);
      c.setConsistencyPruningEvent(a, event);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      c.removeConstraint();
      assertThat(a.sizeConstraints()).as("event " + event).isZero();
      a.domain.in(0, a, new IntervalDomain(3, 3), new IntervalDomain(3, 3));
      assertThat(store.consistency()).isTrue();
      assertThat(b.domain.glb().isEmpty()).as("event " + event).isTrue();
    }
  }

  /**
   * SetVar(store, name, e1, e2) compared e2 - e1 with 63 and built the cardinality 0..e2 - e1 + 1
   * in int: for more than 2^31 elements the lub became 64 or 1 element and the cardinality empty or
   * 0, so a set over MIN_VALUE..MAX_VALUE could not hold 7.
   */
  @Test
  void setVariableOverMoreThanTwoToThe31ElementsKeepsItsLub() {
    int[][] ranges = {
      {Integer.MIN_VALUE, Integer.MAX_VALUE},
      {-2_000_000_000, 2_000_000_000},
      {0, Integer.MAX_VALUE}
    };
    for (int[] range : ranges) {
      Store store = new Store();
      SetVar s = new SetVar(store, "s", range[0], range[1]);
      assertThat(s.domain.lub().min()).isEqualTo(range[0]);
      assertThat(s.domain.lub().max()).isEqualTo(range[1]);
      assertThat(s.domain.card().max()).isEqualTo(Integer.MAX_VALUE);
      store.impose(new EinA(7, s));
      assertThat(store.consistency()).as("%s..%s", range[0], range[1]).isTrue();
      assertThat(s.domain.glb().contains(7)).isTrue();
    }
  }

  @Test
  void setValueEnumerationAfterDomainHasChangedListsEachSetOnce() {
    // domainHasChanged restarted at place 0 instead of 1, so the greatest lower bound came twice
    BoundSetDomain d = new BoundSetDomain(new IntervalDomain(5, 5), new IntervalDomain(5, 7));
    SetDomainValueEnumeration e = (SetDomainValueEnumeration) d.valueEnumeration();
    e.nextSetElement();
    e.domainHasChanged();
    List<String> sets = new ArrayList<>();
    while (e.hasMoreElements()) {
      sets.add(e.nextSetElement().toString());
    }
    assertThat(sets).hasSize(4).doesNotHaveDuplicates();
  }

  @Test
  void elementSetKeepsAnIndexBesideIntegerMinValue() {
    // ElementSet computed index - 1 - indexOffset in int: for an index value Integer.MIN_VALUE it
    // wrapped to a position past the list, and the walk over the index values stopped there,
    // before the valid index, so the store failed
    for (int offset : new int[] {0, 5, Integer.MAX_VALUE - 2}) {
      Store store = new Store();
      IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE);
      d.unionAdapt(1 + offset, 1 + offset);
      IntVar index = new IntVar(store, "i", d);
      SetVar value =
          new SetVar(
              store, "v", new BoundSetDomain(new IntervalDomain(), new IntervalDomain(0, 5)));
      IntDomain[] list = {new IntervalDomain(1, 2), new IntervalDomain(3, 3)};
      store.impose(new ElementSet(index, list, value, offset));
      assertThat(store.consistency()).as("offset %s", offset).isTrue();
      assertThat(index.value()).isEqualTo(1 + offset);
      assertThat(value.domain.glb().eq(new IntervalDomain(1, 2))).isTrue();
    }
  }

  @Test
  void notAinSAndNotSinAFailOnAConstantOfIntegerMaxValueElements() {
    // notConsistency compared a size with getSize() + 1, which wrapped to Integer.MIN_VALUE for a
    // set of 2^31 - 1 or more elements, so Not(AinS) and Not(SinA) returned before failing
    IntDomain big = new IntervalDomain(1, Integer.MAX_VALUE);
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 2);
    store.impose(new Not(new AinS(a, big)));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    SetVar g = new SetVar(store, "g", new BoundSetDomain(big, big));
    store.impose(new Not(new SinA(new IntervalDomain(1, 2), g)));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void sumWeightedSetBoundsTheTotalByTheHeaviestElementsTheCardinalityAllows() {
    // the upper bound of the total added the weight of the last required element, which belongs
    // to the lower bound only: a in {}..{1,2,3} with card 2..3 and weights 1,2,3 gave 3..8
    Store store = new Store();
    SetVar a = new SetVar(store, "a", 1, 3);
    store.impose(new CardA(a, 2, 3));
    IntVar total = new IntVar(store, "total", 0, 100);
    store.impose(new SumWeightedSet(a, new int[] {1, 2, 3}, new int[] {1, 2, 3}, total));
    assertThat(store.consistency()).isTrue();
    assertThat(total.min()).isEqualTo(3);
    assertThat(total.max()).isEqualTo(6);
  }

  @Test
  void sumWeightedSetFailsWhenTheRequiredWeightExceedsTheIntRange() {
    // the lower bound of the total was clamped to Integer.MAX_VALUE by long2int, so required
    // elements weighing 2 + 2147483646 accepted a total of Integer.MAX_VALUE
    Store store = new Store();
    SetVar a =
        new SetVar(
            store, "a", new BoundSetDomain(new IntervalDomain(1, 2), new IntervalDomain(1, 2)));
    IntVar total = new IntVar(store, "total", 0, Integer.MAX_VALUE);
    store.impose(
        new SumWeightedSet(a, new int[] {1, 2}, new int[] {2, Integer.MAX_VALUE - 1}, total));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void strictSinAFailsOnASetVariableEqualToAConstantOfIntegerMaxValueElements() {
    // consistency bounded the cardinality of a from below by getSize() + 1, which wrapped to
    // Integer.MIN_VALUE for a set of 2^31 - 1 elements, so a equal to the set was accepted
    IntDomain big = new IntervalDomain(1, Integer.MAX_VALUE);
    Store store = new Store();
    SetVar a = new SetVar(store, "a", new BoundSetDomain(big, big));
    store.impose(new SinA(big, a, true));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    SetVar b =
        new SetVar(store, "b", new BoundSetDomain(big, new IntervalDomain(0, Integer.MAX_VALUE)));
    store.impose(new SinA(big, b, true));
    assertThat(store.consistency()).isTrue();
  }

  @Test
  void reifiedXinAKeepsOnlyTheBoundsOfASparseLubInALargeVariableUnderLcg() {
    // set_in_reif(x, a, b) with b = 1 in search restricted x to the lub {0, 500000} of a; under
    // lazy clause generation every value removed between them was an atom
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1_000_000, 1_000_000);
    IntervalDomain lub = new IntervalDomain(0, 0);
    lub.unionAdapt(500_000, 500_000);
    SetVar a = new SetVar(store, "a", new BoundSetDomain(new IntervalDomain(), lub));
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XinA(x, a), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x.min()).isZero();
    assertThat(x.max()).isEqualTo(500_000);
    store.setLevel(store.level + 1);
    // a value between the bounds that is no element of a fails
    x.domain.in(store.level, x, 1, 499_999);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void negatedXinAKeepsOnlyTheBoundsOutsideAWideGlbInALargeVariableUnderLcg() {
    // set_in_reif(x, a, b) with b = 0 in search removed the glb 5..999995 of a from the middle of
    // x; under lazy clause generation every value removed was an atom (out of memory at 1e8)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1_000_000);
    SetVar a =
        new SetVar(
            store,
            "a",
            new BoundSetDomain(new IntervalDomain(5, 999_995), new IntervalDomain(0, 1_000_000)));
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XinA(x, a), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    store.setLevel(store.level + 1);
    // a value of the glb fails
    x.domain.in(store.level, x, 500_000, 500_000);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  /**
   * BoundSetDomain.emptyDomain, returned by intersect, is shared by the whole JVM: addDom on such a
   * result, a change of its glb or lub, or a set variable created with BoundSetDomain.EMPTY and
   * given elements by addDom, changed it for every later caller.
   */
  @Test
  void sharedEmptySetDomainStaysEmpty() {
    SetDomain empty = new BoundSetDomain(1, 3).intersect(new IntervalDomain(5, 6));
    try {
      assertThat(empty.isEmpty()).isTrue();
      assertThatThrownBy(() -> empty.addDom(new IntervalDomain(7, 8)))
          .isInstanceOf(UnsupportedOperationException.class);
      assertThatThrownBy(() -> empty.lub().unionAdapt(7, 8))
          .isInstanceOf(UnsupportedOperationException.class);
      assertThatThrownBy(() -> empty.glb().unionAdapt(7, 8))
          .isInstanceOf(UnsupportedOperationException.class);
      empty.card().unionAdapt(3, 4);

      Store store = new Store();
      SetVar s = new SetVar(store, "s", BoundSetDomain.EMPTY);
      s.addDom(1, 3);
      assertThat(s.dom().lub().eq(new IntervalDomain(1, 3))).isTrue();

      assertThat(BoundSetDomain.EMPTY.isEmpty()).isTrue();
      assertThat(BoundSetDomain.EMPTY.card().eq(new IntervalDomain(0, 0))).isTrue();
      assertThat(new BoundSetDomain(1, 3).intersect(new IntervalDomain(5, 6)).isEmpty()).isTrue();
    } finally {
      // without the protection, leave the shared domain empty for the other tests
      BoundSetDomain.emptyDomain.glbDomain = new IntervalDomain();
      BoundSetDomain.emptyDomain.lubDomain = new IntervalDomain();
      BoundSetDomain.emptyDomain.cardDomain = new IntervalDomain(0, 0);
    }
  }
}
