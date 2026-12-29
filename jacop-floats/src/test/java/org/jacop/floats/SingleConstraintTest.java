/*
 * SingleConstraintTest.java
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
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.floats;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;
import static org.assertj.core.api.Assertions.offset;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;

import java.io.ByteArrayOutputStream;
import java.io.PrintStream;
import java.lang.ref.WeakReference;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.time.Duration;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.function.BiFunction;
import java.util.function.DoubleUnaryOperator;
import java.util.function.Function;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.IfThen;
import org.jacop.constraints.Implies;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.XeqC;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.AbsPeqR;
import org.jacop.floats.constraints.AcosPeqR;
import org.jacop.floats.constraints.AsinPeqR;
import org.jacop.floats.constraints.AtanPeqR;
import org.jacop.floats.constraints.CosPeqR;
import org.jacop.floats.constraints.CosPeqRdecomposed;
import org.jacop.floats.constraints.Derivative;
import org.jacop.floats.constraints.ElementFloat;
import org.jacop.floats.constraints.ElementFloatVariable;
import org.jacop.floats.constraints.EquationSystem;
import org.jacop.floats.constraints.ExpPeqR;
import org.jacop.floats.constraints.HyperbolicPeqR;
import org.jacop.floats.constraints.LinearFloat;
import org.jacop.floats.constraints.LnPeqR;
import org.jacop.floats.constraints.Max;
import org.jacop.floats.constraints.Min;
import org.jacop.floats.constraints.PdivCeqR;
import org.jacop.floats.constraints.PdivQeqR;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PgtQ;
import org.jacop.floats.constraints.PgteqC;
import org.jacop.floats.constraints.PgteqQ;
import org.jacop.floats.constraints.PltC;
import org.jacop.floats.constraints.PltQ;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.constraints.PlteqQ;
import org.jacop.floats.constraints.PminusCeqR;
import org.jacop.floats.constraints.PminusQeqR;
import org.jacop.floats.constraints.PmulCeqR;
import org.jacop.floats.constraints.PmulQeqR;
import org.jacop.floats.constraints.PneqC;
import org.jacop.floats.constraints.PneqQ;
import org.jacop.floats.constraints.PowPeqR;
import org.jacop.floats.constraints.PplusCeqR;
import org.jacop.floats.constraints.PplusQeqR;
import org.jacop.floats.constraints.RoundPeqX;
import org.jacop.floats.constraints.SinPeqR;
import org.jacop.floats.constraints.SqrtPeqR;
import org.jacop.floats.constraints.SumFloat;
import org.jacop.floats.constraints.TanPeqR;
import org.jacop.floats.constraints.XeqP;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.floats.search.SplitSelectFloat;
import org.jacop.search.ConsistencyListener;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMin;
import org.jacop.search.PrioritySearch;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SimpleSolutionListener;
import org.junit.jupiter.api.Test;

/** Tests of single float constraints. */
class SingleConstraintTest {

  /**
   * LinearFloat finds a changed variable by scanning short lists and through a table of store
   * indices for lists longer than eight; either way the change of any variable, at any level, must
   * reach the propagation.
   */
  @Test
  void testLinearFloatPropagatesChangesOfEveryVariable() {
    for (int n : new int[] {3, 12, 40}) {
      Store store = new Store();
      FloatVar[] x = new FloatVar[n];
      double[] w = new double[n];
      for (int i = 0; i < n; i++) {
        x[i] = new FloatVar(store, "x" + i, 0, 10);
        w[i] = 1;
      }
      store.impose(new LinearFloat(x, w, "==", 5));
      assertThat(store.consistency()).isTrue();
      assertThat(x[0].max()).isCloseTo(5, offset(1e-9));
      for (int changed = 0; changed < n; changed++) {
        store.setLevel(store.level + 1);
        x[changed].domain.inMin(store.level, x[changed], 3);
        assertThat(store.consistency()).isTrue();
        for (int i = 0; i < n; i++) {
          if (i != changed) {
            assertThat(x[i].max())
                .as("n=%d changed=%d i=%d", n, changed, i)
                .isCloseTo(2, offset(1e-9));
          }
        }
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        assertThat(x[(changed + 1) % n].max()).isCloseTo(5, offset(1e-9));
      }
    }
  }

  @Test
  void testComparisonsRejectNaNConstant() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);

    // p < NaN pruned nothing and p = NaN gave p the domain NaN..NaN
    assertThatThrownBy(() -> new PltC(p, Double.NaN)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new PgtC(p, Double.NaN)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new PeqC(p, Double.NaN)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testComparisonWithInfiniteConstantStillAccepted() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    store.impose(new PltC(p, Double.POSITIVE_INFINITY));

    assertThat(store.consistency()).isTrue();
    assertThat(p.min()).isEqualTo(0.0);
    assertThat(p.max()).isEqualTo(1.0);
  }

  @Test
  void testArithmeticRejectsNonFiniteConstant() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    FloatVar r = new FloatVar(store, "r", 0, 10);

    // p * NaN = r gave r = 0
    assertThatThrownBy(() -> new PmulCeqR(p, Double.NaN, r))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new PmulCeqR(p, Double.POSITIVE_INFINITY, r))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new PplusCeqR(p, Double.NaN, r))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testDivisionByConstantZeroRejected() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    FloatVar r = new FloatVar(store, "r", 0, 10);

    // p / 0 = r was decomposed as r * 0 = p, which accepts p = 0 with any r
    assertThatThrownBy(() -> new PdivCeqR(p, 0, r)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testDivisionByVariableZeroFails() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 0);
    FloatVar q = new FloatVar(store, "q", 0, 0);
    FloatVar r = new FloatVar(store, "r", 0, 10);
    store.impose(new PdivQeqR(p, q, r));

    // 0 / 0 = r was accepted for any r
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testDivisionByVariable() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 6, 6);
    FloatVar q = new FloatVar(store, "q", 2, 3);
    FloatVar r = new FloatVar(store, "r", 0, 10);
    store.impose(new PdivQeqR(p, q, r));

    assertThat(store.consistency()).isTrue();
    assertThat(r.min()).isCloseTo(2.0, offset(1e-9));
    assertThat(r.max()).isCloseTo(3.0, offset(1e-9));
  }

  @Test
  void testLinearFloatRejectsBadArguments() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);

    assertThatThrownBy(() -> new LinearFloat(new FloatVar[] {}, new double[] {}, "==", 0))
        .isInstanceOf(IllegalArgumentException.class);
    // an unknown relation was taken to be ==
    assertThatThrownBy(() -> new LinearFloat(new FloatVar[] {p}, new double[] {1}, "<>", 0))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(
            () -> new LinearFloat(new FloatVar[] {p}, new double[] {Double.NaN}, "==", 0))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(
            () -> new LinearFloat(new FloatVar[] {p}, new double[] {1}, "==", Double.NaN))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testElementFloatRejectsNaN() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    IntVar index = new IntVar(store, "index", 1, 2);

    assertThatThrownBy(() -> new ElementFloat(index, new double[] {Double.NaN, 0.5}, p))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testEquationSystemRejectsNullVariables() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);

    assertThatThrownBy(() -> new EquationSystem(store, new FloatVar[] {null}, new FloatVar[] {p}))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testRemovingTheLastPointOfADomainWakesBoundConstraints() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", points(0, 1, 2));
    FloatVar q = new FloatVar(store, "q", 0, 2);
    store.impose(new PlteqQ(q, p));
    assertThat(store.consistency()).isTrue();

    // removing 2 lowered max(p) but was announced as ANY, so q <= p was not woken
    store.setLevel(1);
    p.domain.inComplement(store.level, p, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(q.max()).isEqualTo(1.0);

    // the same at the level where p's domain was already copied
    p.domain.inComplement(store.level, p, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(q.max()).isEqualTo(0.0);
  }

  @Test
  void testRemovingAPointThatLeavesASingletonIsAGroundEvent() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", points(0, 1));
    FloatVar q = new FloatVar(store, "q", points(0, 1));
    store.impose(new Not(new PeqQ(p, q)));
    assertThat(store.consistency()).isTrue();

    // q = 0 removed 0 from p, which left p = 1 and threw "Wrong event generated"
    store.setLevel(1);
    q.domain.in(store.level, q, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(p.singleton(1)).isTrue();
  }

  @Test
  void testRoundOfAHalfIsAwayFromZero() {
    for (double half : new double[] {-1.5, -0.5, 0.5, 1.5}) {
      Store store = new Store();
      FloatVar p = new FloatVar(store, "p", half, half);
      IntVar x = new IntVar(store, "x", -3, 3);
      RoundPeqX round = new RoundPeqX(p, x);
      store.impose(round);

      // p = 0.5 has round(p) = 1 but p was restricted to (x - 0.5, x + 0.5), which fails
      assertThat(store.consistency()).as("round(%s)", half).isTrue();
      assertThat(x.value()).isEqualTo((int) Math.round(Math.abs(half)) * (int) Math.signum(half));
      assertThat(round.satisfied()).isTrue();
    }

    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    IntVar x = new IntVar(store, "x", 1, 1);
    store.impose(new RoundPeqX(p, x));
    assertThat(store.consistency()).isTrue();
    assertThat(p.min()).isEqualTo(0.5);
  }

  @Test
  void testElementSatisfiedWithIndexOutsideTheList() {
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 3, 3);
    FloatVar value = new FloatVar(store, "value", 0.5, 0.5);
    FloatVar a = new FloatVar(store, "a", 0.5, 0.5);
    FloatVar b = new FloatVar(store, "b", 0.5, 0.5);
    ElementFloat element = new ElementFloat(index, new double[] {0.5, 0.5}, value);
    ElementFloatVariable elementVariable =
        new ElementFloatVariable(index, new FloatVar[] {a, b}, value);
    store.impose(element);
    store.impose(elementVariable);

    // satisfied() before the first consistency read list[2]
    assertThat(element.satisfied()).isFalse();
    assertThat(elementVariable.satisfied()).isFalse();
    assertThat(store.consistency()).isFalse();
  }

  private static FloatIntervalDomain points(double... values) {
    FloatIntervalDomain domain = new FloatIntervalDomain();
    for (double v : values) {
      domain.unionAdapt(v, v);
    }
    return domain;
  }

  @Test
  void testAdditionNotSatisfiedWhenSumIsTooSmall() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 1, 1);
    FloatVar q = new FloatVar(store, "q", 1, 1);
    FloatVar r = new FloatVar(store, "r", 0, 0);
    IntVar b = new IntVar(store, "b", 0, 1);

    // satisfied() tested r - p - q < epsilon without abs, so 1 + 1 = 0 counted as satisfied
    PplusQeqR sum = new PplusQeqR(p, q, r);
    assertThat(sum.satisfied()).isFalse();
    PplusCeqR sumC = new PplusCeqR(p, 1, r);
    assertThat(sumC.satisfied()).isFalse();

    store.impose(new Reified(new PplusQeqR(p, q, r), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.value()).isZero();
  }

  @Test
  void testAdditionWithConstantReifiedWhenGround() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 1, 1);
    FloatVar r = new FloatVar(store, "r", 0, 0);
    IntVar b = new IntVar(store, "b", 0, 1);

    store.impose(new Reified(new PplusCeqR(p, 1, r), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.value()).isZero();
  }

  /**
   * Two sums x + x whose results miss each other by two ulps fail at once: r - x did not narrow x
   * by itself, so x lost an ulp per pass and the node took about 10^14 passes to fail
   * (FloatPropagationFuzzTest "PplusQeqR x+x & PplusQeqR x+x" with xseed 59).
   */
  @Test
  void testTwiceTheSameVariableReachesItsFixpointAtOnce() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          FloatVar x = new FloatVar(store, "x", -0.2985134456065404, -0.14925672280327026);
          FloatVar r1 = new FloatVar(store, "r1", -0.4477701684098105, -0.2985134456065405);
          FloatVar r2 = new FloatVar(store, "r2", -0.597026891213081, -0.4477701684098107);
          store.impose(new PplusQeqR(x, x, r1));
          store.impose(new PplusQeqR(x, x, r2));
          assertThat(store.consistency()).isFalse();
        });

    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -10, 10);
    FloatVar r = new FloatVar(store, "r", 3, 5);
    store.impose(new PplusQeqR(x, x, r));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isCloseTo(1.5, offset(1e-12));
    assertThat(x.max()).isCloseTo(2.5, offset(1e-12));
  }

  @Test
  void testMultiplicationWithProductSameAsFactor() {
    // p * q = p was propagated as q = 1, which loses p = 0 with any q
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 0);
    FloatVar q = new FloatVar(store, "q", 2, 3);
    store.impose(new PmulQeqR(p, q, p));
    assertThat(store.consistency()).isTrue();
    assertThat(q.min()).isEqualTo(2.0);
    assertThat(q.max()).isEqualTo(3.0);

    store = new Store();
    FloatVar p2 = new FloatVar(store, "p", 2, 3);
    FloatVar q2 = new FloatVar(store, "q", 0, 0);
    store.impose(new PmulQeqR(p2, q2, q2));
    assertThat(store.consistency()).isTrue();

    // p * q = p with p not containing 0 forces q = 1, with q not containing 1 forces p = 0
    store = new Store();
    FloatVar p3 = new FloatVar(store, "p", 1, 2);
    FloatVar q3 = new FloatVar(store, "q", 0, 4);
    store.impose(new PmulQeqR(p3, q3, p3));
    assertThat(store.consistency()).isTrue();
    assertThat(q3.singleton(1.0)).isTrue();

    store = new Store();
    FloatVar p4 = new FloatVar(store, "p", -1, 2);
    FloatVar q4 = new FloatVar(store, "q", 2, 4);
    store.impose(new PmulQeqR(p4, q4, p4));
    assertThat(store.consistency()).isTrue();
    assertThat(p4.singleton(0.0)).isTrue();
  }

  @Test
  void testSquareRootOfItself() {
    // sqrt(x) = x has the solutions 0 and 1, but x = 0 failed
    for (double v : new double[] {0, 1}) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", v, v);
      store.impose(new SqrtPeqR(x, x));
      assertThat(store.consistency()).isTrue();
    }
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 2, 2);
    store.impose(new SqrtPeqR(x, x));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testDivisionByVariableWithZeroBound() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 0);
    FloatVar q = new FloatVar(store, "q", 0, 1.5);
    FloatVar r = new FloatVar(store, "r", 2, 2);
    store.impose(new PdivQeqR(p, q, r));

    // R * Q = P accepted Q = 0, so 0 / q = 2 was consistent and search reported q = 0
    assertThat(store.consistency()).isFalse();

    store = new Store();
    p = new FloatVar(store, "p", 0, 0);
    q = new FloatVar(store, "q", -1, 0);
    r = new FloatVar(store, "r", -1, 2);
    store.impose(new PdivQeqR(p, q, r));
    assertThat(store.consistency()).isTrue();
    assertThat(q.max()).isLessThan(0.0);
    assertThat(r.singleton(0.0)).isTrue();
  }

  @Test
  void testLinearFloatDisequalityWhenGroundAfterImpose() {
    // variables ground after impose stay in the tree, whose outward rounded bounds never let
    // != fail on an exactly equal sum
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1.75, -0.5);
    FloatVar y = new FloatVar(store, "y", -1.5, -0.5);
    store.impose(new SumFloat(new FloatVar[] {x}, "!=", y));
    x.domain.in(store.level, x, -0.75, -0.75);
    y.domain.in(store.level, y, -0.75, -0.75);
    assertThat(store.consistency()).isFalse();

    store = new Store();
    FloatVar z = new FloatVar(store, "z", -1, 0.25);
    store.impose(new Not(new LinearFloat(new FloatVar[] {z}, new double[] {2}, "==", -0.5)));
    z.domain.in(store.level, z, -0.25, -0.25);
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testAbsAndSqrtNotSatisfiedByNegativeResult() {
    // |1| = -1 and sqrt(1) = -1 counted as satisfied: AbsPeqR compared -p with q, SqrtPeqR checked
    // only r * r = p
    Store store = new Store();
    FloatVar one = new FloatVar(store, "one", 1, 1);
    FloatVar minusOne = new FloatVar(store, "minusOne", -1, -1);
    assertThat(new AbsPeqR(one, minusOne).satisfied()).isFalse();
    assertThat(new AbsPeqR(minusOne, one).satisfied()).isTrue();
    assertThat(new SqrtPeqR(one, minusOne).satisfied()).isFalse();
    assertThat(new SqrtPeqR(one, one).satisfied()).isTrue();
  }

  @Test
  void testLinearFloatUnderImplies() {
    // Implies does not forward variable changes, so the tree of LinearFloat stayed at its initial
    // bounds and -x != 0.5 counted as satisfied with x = -0.5
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    LinearFloat linear = new LinearFloat(new FloatVar[] {x}, new double[] {-1}, "!=", 0.5);
    store.impose(new Implies(b, linear));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    x.domain.in(store.level, x, -0.5, -0.5);
    assertThat(linear.satisfied()).isFalse();
    assertThat(linear.notSatisfied()).isTrue();
    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isZero();
  }

  @Test
  void testLinearFloatUnderIfThenAfterBacktracking() {
    // IfThen imposes its consequence at a search level, so LinearFloat must go back to its nested
    // mode, and resynchronise its tree, once that level is removed
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1, 0.75);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(
        new IfThen(
            new XeqC(b, 1), new LinearFloat(new FloatVar[] {x}, new double[] {1}, ">=", 0.25)));
    assertThat(store.consistency()).isTrue();

    int accepted = 0;
    for (double v : new double[] {-1, -0.75, -0.5, -0.25, 0, 0.5, 0.75}) {
      for (int bv = 0; bv <= 1; bv++) {
        store.setLevel(1);
        try {
          x.domain.in(store.level, x, v, v);
          if (store.consistency()) {
            store.setLevel(2);
            b.domain.in(store.level, b, bv, bv);
            if (store.consistency()) {
              accepted++;
            }
            store.removeLevel(2);
          }
        } catch (FailException _) {
          // not accepted
        }
        store.removeLevel(2);
        store.removeLevel(1);
        store.setLevel(0);
      }
    }
    // b = 0 for every x, and b = 1 for x = 0.5 and x = 0.75
    assertThat(accepted).isEqualTo(9);
  }

  @Test
  void testExpSatisfiedChecksBothSides() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 0);
    FloatVar q = new FloatVar(store, "q", 5, 5);
    FloatVar r = new FloatVar(store, "r", 0.5, 0.5);
    FloatVar one = new FloatVar(store, "one", 1, 1);

    // exp(0) = 1, but satisfied() only checked exp(p) - q <= precision and accepted any q >= 1
    assertThat(new ExpPeqR(p, q).satisfied()).isFalse();
    assertThat(new ExpPeqR(p, r).satisfied()).isFalse();
    assertThat(new ExpPeqR(p, one).satisfied()).isTrue();
  }

  @Test
  void testInverseTrigonometricResultsStayOnPrincipalBranch() {
    checkInverse(AsinPeqR::new, Math::asin, new double[] {-1, -0.5, 0, 0.25, 0.5, 1});
    checkInverse(AcosPeqR::new, Math::acos, new double[] {-1, -0.5, 0, 0.25, 0.5, 1});
    checkInverse(AtanPeqR::new, Math::atan, new double[] {-1e6, -2, -0.5, 0, 0.25, 1, 3});

    // other branches of sin(r) = p, cos(r) = p and tan(r) = p were accepted
    assertThat(groundInverse(AsinPeqR::new, 0.5, 5 * FloatDomain.PI / 6)).isFalse();
    assertThat(groundInverse(AcosPeqR::new, 0.5, -FloatDomain.PI / 3)).isFalse();
    assertThat(groundInverse(AtanPeqR::new, 1, 5 * FloatDomain.PI / 4)).isFalse();
    assertThat(groundInverse(AsinPeqR::new, 0.5, FloatDomain.PI / 6)).isTrue();
    assertThat(groundInverse(AcosPeqR::new, 0.5, FloatDomain.PI / 3)).isTrue();
    assertThat(groundInverse(AtanPeqR::new, 1, FloatDomain.PI / 4)).isTrue();
    // ground pairs (x, f(x)) that the forward function maps back only approximately
    for (double x : new double[] {-0.9999, 0.3, 0.9999}) {
      assertThat(groundInverse(AsinPeqR::new, x, Math.asin(x))).as("asin %s", x).isTrue();
      assertThat(groundInverse(AcosPeqR::new, x, Math.acos(x))).as("acos %s", x).isTrue();
    }
    for (double x : new double[] {-61315.44894204959, 41.553635841197824, 9939.357064796095}) {
      assertThat(groundInverse(AtanPeqR::new, x, Math.atan(x))).as("atan %s", x).isTrue();
    }
  }

  /**
   * A result bound at atan(x) keeps x: tan of the bound misses x by up to a few ulps (tan(atan(2))
   * is 1.9999999999999996), since tan multiplies the rounding of the bound by 1 + x^2, and the
   * solution (2, atan(2)) of XeqP and AtanPeqR was removed (FloatPropagationFuzzTest).
   */
  @Test
  void testAtanResultBoundKeepsItsArgument() {
    Random random = new Random(5);
    for (int k = 0; k < 2000; k++) {
      double x = k == 0 ? 2 : (2 * random.nextDouble() - 1) * Math.pow(10, random.nextInt(9) - 3);
      double y = Math.atan(x);
      Store store = new Store();
      FloatVar p = new FloatVar(store, "p", x - 1, x + 1);
      FloatVar r = new FloatVar(store, "r", -2, y);
      store.impose(new AtanPeqR(p, r));
      assertThat(store.consistency()).as("atan %s", x).isTrue();
      assertThat(p.max()).as("p max for r <= atan(%s)", x).isGreaterThanOrEqualTo(x);

      store = new Store();
      p = new FloatVar(store, "p", x - 1, x + 1);
      r = new FloatVar(store, "r", y, 2);
      store.impose(new AtanPeqR(p, r));
      assertThat(store.consistency()).as("atan %s", x).isTrue();
      assertThat(p.min()).as("p min for r >= atan(%s)", x).isLessThanOrEqualTo(x);
    }
  }

  /**
   * A result bound at acos(x) keeps x: cos of the bound misses x by an ulp (cos(acos(0)) is
   * 6.1e-17), and the solution (0, -0.06, -0.0, acos(-0.0)) of PmulQeqR and AcosPeqR was removed
   * (FloatPropagationFuzzTest).
   */
  @Test
  void testAcosResultBoundKeepsItsArgument() {
    Random random = new Random(7);
    for (int k = 0; k < 2000; k++) {
      double x = k == 0 ? 0 : k == 1 ? -0.0 : 2 * random.nextDouble() - 1;
      double y = Math.acos(x);
      Store store = new Store();
      FloatVar p = new FloatVar(store, "p", -1, 1);
      FloatVar r = new FloatVar(store, "r", y, 4);
      store.impose(new AcosPeqR(p, r));
      assertThat(store.consistency()).as("acos %s", x).isTrue();
      assertThat(p.max()).as("p max for r >= acos(%s)", x).isGreaterThanOrEqualTo(x);

      store = new Store();
      p = new FloatVar(store, "p", -1, 1);
      r = new FloatVar(store, "r", -1, y);
      store.impose(new AcosPeqR(p, r));
      assertThat(store.consistency()).as("acos %s", x).isTrue();
      assertThat(p.min()).as("p min for r <= acos(%s)", x).isLessThanOrEqualTo(x);
    }
  }

  /**
   * A result bound at exp(x) or ln(x) keeps x: the inverse of a rounded bound misses x by more than
   * an ulp, since exp multiplies the rounding of its argument by the argument, and a result at most
   * ln(291702.1017107711) cut 291702.1017107711 from the argument of LnPeqR (random checks, 26% of
   * the arguments of ln and 0.3% of those of exp were cut).
   */
  @Test
  void testExpAndLnResultBoundsKeepTheirArgument() {
    Random random = new Random(11);
    for (int k = 0; k < 2000; k++) {
      double x = k == 0 ? 291702.1017107711 : Math.pow(10, 16 * random.nextDouble() - 8);
      double y = Math.log(x);
      for (boolean below : new boolean[] {true, false}) {
        Store store = new Store();
        FloatVar p = new FloatVar(store, "p", x / 2, 2 * x);
        FloatVar r = below ? new FloatVar(store, "r", -50, y) : new FloatVar(store, "r", y, 50);
        store.impose(new LnPeqR(p, r));
        assertThat(store.consistency()).as("ln %s", x).isTrue();
        assertThat(p.min()).as("ln %s below %s", x, below).isLessThanOrEqualTo(x);
        assertThat(p.max()).as("ln %s below %s", x, below).isGreaterThanOrEqualTo(x);

        store = new Store();
        p = new FloatVar(store, "p", y - 1, y + 1);
        double e = Math.exp(y);
        r = below ? new FloatVar(store, "r", 0, e) : new FloatVar(store, "r", e, 1e9);
        store.impose(new ExpPeqR(p, r));
        assertThat(store.consistency()).as("exp %s", y).isTrue();
        assertThat(p.min()).as("exp %s below %s", y, below).isLessThanOrEqualTo(y);
        assertThat(p.max()).as("exp %s below %s", y, below).isGreaterThanOrEqualTo(y);
      }
    }
  }

  @Test
  void testAtanToStringKeepsArgumentOrder() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    FloatVar r = new FloatVar(store, "r", 0, 1);

    // printed AtanPeqR(r, p), unlike AsinPeqR and AcosPeqR
    assertThat(new AtanPeqR(p, r).toString()).contains("AtanPeqR(p");
    assertThat(new AsinPeqR(p, r).toString()).contains("AsinPeqR(p");
  }

  @Test
  void testTrigonometricFunctionsKeepTheirValueFarFromZero() {
    double[] points = {10, 100, 1e5, -1e5, 1e10, -1e10, 1e15, 1e20, 1e100};
    checkTrigonometric(SinPeqR::new, Math::sin, points);
    checkTrigonometric(CosPeqR::new, Math::cos, points);
    checkTrigonometric(TanPeqR::new, Math::tan, points);
  }

  /**
   * Ground p, or give it a small interval around a point, and check that r keeps f of the samples.
   * Reducing p by multiples of 2 * PI in doubles moved r off f(p): sin(100) was pruned to a value
   * 3e-15 away from Math.sin(100), sin(1e10) 3e-7 away and sin(1e100) to an unrelated value.
   */
  private static void checkTrigonometric(
      BiFunction<FloatVar, FloatVar, Constraint> build, DoubleUnaryOperator f, double[] points) {
    for (double x : points) {
      for (double width : new double[] {0, Math.ulp(x) * 8, 0.25}) {
        Store store = new Store();
        FloatVar p = new FloatVar(store, "p", x, x + width);
        FloatVar r = new FloatVar(store, "r", -1e150, 1e150);
        Constraint c = build.apply(p, r);
        store.impose(c);

        assertThat(store.consistency()).as("%s", c).isTrue();
        for (int i = 0; i <= 4; i++) {
          double value = f.applyAsDouble(width == 0 ? x : x + width * i / 4);
          assertThat(r.min()).as("%s, sample %s", c, i).isLessThanOrEqualTo(value);
          assertThat(r.max()).as("%s, sample %s", c, i).isGreaterThanOrEqualTo(value);
        }
        if (width == 0) {
          assertThat(r.max() - r.min()).as("%s", c).isLessThan(1e-12 * (1 + Math.abs(r.min())));
        }
      }
    }
  }

  @Test
  void testExpAndLnAcceptGroundPairs() {
    // exp(x) rounded to a double maps back to x only approximately: both directions pruned with
    // outward rounding and failed although the pair agrees within the float precision
    for (double x : new double[] {-3, 0.021939883301229743, 0.5, 11.197850576036105}) {
      assertThat(groundInverse(ExpPeqR::new, x, Math.exp(x))).as("exp %s", x).isTrue();
    }
    for (double x : new double[] {0.0069290397440928755, 2, 72973.42232045328}) {
      assertThat(groundInverse(LnPeqR::new, x, Math.log(x))).as("ln %s", x).isTrue();
    }
    assertThat(groundInverse(ExpPeqR::new, 0.5, Math.exp(0.5) + 1e-6)).isFalse();
    assertThat(groundInverse(LnPeqR::new, 2, Math.log(2) - 1e-6)).isFalse();
    // ln(0) = -infinity passed the precision test
    assertThat(groundInverse(ExpPeqR::new, 1, 0)).isFalse();
    assertThat(groundInverse(LnPeqR::new, 0, 0.25)).isFalse();
  }

  @Test
  void testTrigonometricWithTheSameVariableOnBothSides() {
    // sin(x) = x shrank the bounds of x towards 0 by about x^3 per pass and looped for hours
    for (BiFunction<FloatVar, FloatVar, Constraint> f :
        List.<BiFunction<FloatVar, FloatVar, Constraint>>of(
            SinPeqR::new, AsinPeqR::new, AtanPeqR::new)) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", -1, 1);
      Constraint c = f.apply(x, x);
      store.impose(c);
      assertTimeoutPreemptively(Duration.ofSeconds(10), () -> store.consistency(), c::toString);
      assertThat(x.min()).as("%s", c).isLessThanOrEqualTo(0);
      assertThat(x.max()).as("%s", c).isGreaterThanOrEqualTo(0);
    }
  }

  @Test
  void testRelationsOfAVariableWithItselfAcceptNoWrongPoint() {
    // one pass of x < x on {-0.5, 0, 0.5} left x = 0 and was not run again, so grounding x to 0
    // changed nothing and the point was accepted; sin(x) = x now stops after one pass, and must
    // still reject the point x = -0.5 that pass leaves
    double[] three = {-0.5, 0, 0.5};
    checkNoPointAccepted(x -> new PltQ(x, x), three);
    checkNoPointAccepted(x -> new PgtQ(x, x), three);
    checkNoPointAccepted(x -> new Not(new PlteqQ(x, x)), three);
    checkNoPointAccepted(x -> new Not(new PgteqQ(x, x)), three);
    checkNoPointAccepted(x -> new SinPeqR(x, x), new double[] {-1.25, -0.75, -0.5, 1.25, 1.5});
    checkNoPointAccepted(x -> new AsinPeqR(x, x), new double[] {-1.5, -1, -0.5, 0.25, 1.5});
    checkNoPointAccepted(x -> new AtanPeqR(x, x), new double[] {-1.75, -1.5, -1, -0.5, 1.75});
  }

  /**
   * A cycle of float orders through a strict one over 1e15..2e15, where an ulp (0.125) is above the
   * precision, moved each bound by one ulp per pass: the root stalled at a weak fixpoint and the
   * search timed out (x {@literal <} y with y {@literal <=} x, two strict orders, a 3-cycle, the
   * mirrored orders, a reified order fixed to 0 or 1). It fails at once. Within the precision (on
   * 0..1) a strict order is decided as before, and an order without a cycle is kept. A precision
   * equal to the ulp makes neighbours equal, so a reified equality closes no cycle there (the first
   * version failed x = y reified true with x {@literal >} y, which has a solution). The rule needs
   * the coarsest precision of later searches declared (FloatDomain.declarePrecisionBound): a
   * float_search of precision 1000 accepts the cycle at 1e15, and an undeclared bound keeps the
   * root as it was.
   */
  @Test
  void testStrictFloatOrderCycleAboveThePrecisionFails() {
    List<BiFunction<FloatVar[], IntVar[], List<Constraint>>> cycles =
        List.of(
            (v, b) -> List.of(new PltQ(v[0], v[1]), new PlteqQ(v[1], v[0])),
            (v, b) -> List.of(new PltQ(v[0], v[1]), new PltQ(v[1], v[0])),
            (v, b) -> List.of(new PltQ(v[0], v[1]), new PltQ(v[1], v[2]), new PltQ(v[2], v[0])),
            (v, b) -> List.of(new PgtQ(v[0], v[1]), new PgteqQ(v[1], v[0])),
            (v, b) -> List.of(new PltQ(v[0], v[1]), new PeqQ(v[1], v[2]), new PlteqQ(v[2], v[0])),
            (v, b) ->
                List.of(
                    new Reified(new PlteqQ(v[0], v[1]), b[0]),
                    new XeqC(b[0], 0),
                    new Reified(new PltQ(v[0], v[1]), b[1]),
                    new XeqC(b[1], 1)));
    double precision = FloatDomain.precision();
    try {
      // the rule holds only below the coarsest precision a later search sets, which the caller
      // declares: undeclared or 1000 (a float_search of precision 1000), the root is kept
      for (double bound : new double[] {precision, Double.NaN, 1000}) {
        FloatDomain.declarePrecisionBound(bound);
        for (int k = 0; k < cycles.size(); k++) {
          for (double[] range : new double[][] {{1e15, 2e15}, {-2e15, -1e15}, {0, 1}}) {
            boolean fails = bound == precision && range[0] != 0;
            assertThat(cycleConsistent(cycles.get(k), range))
                .as("cycle %d over %s, bound %s", k, range[0], bound)
                .isEqualTo(!fails);
          }
        }
      }
      FloatDomain.declarePrecisionBound(precision);
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 1e15, 2e15);
      FloatVar y = new FloatVar(store, "y", 1e15, 2e15);
      FloatVar z = new FloatVar(store, "z", 1e15, 2e15);
      store.impose(new PltQ(x, y));
      store.impose(new PltQ(y, z));
      store.impose(new PlteqQ(x, z));
      assertThat(store.consistency()).isTrue();

      // a precision equal to the ulp (0.125 at 1e15) takes x one ulp above y as equal (PeqQ), so
      // x = y reified true with x > y has a solution, which the cycle must not remove
      FloatDomain.setPrecision(0.125);
      FloatDomain.declarePrecisionBound(0.125);
      Store eq = new Store();
      FloatVar p = new FloatVar(eq, "p", 1e15, 1e15 + 100.125);
      FloatVar q = new FloatVar(eq, "q", 1e15, 1e15 + 100.125);
      eq.impose(new Reified(new PeqQ(p, q), new IntVar(eq, "b", 1, 1)));
      eq.impose(new PgtQ(p, q));
      assertThat(eq.consistency()).isTrue();
      DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(search.labeling(eq, new SplitSelectFloat<>(eq, new FloatVar[] {p, q}, null)))
          .isTrue();
      assertThat(p.min()).isEqualTo(Math.nextUp(q.min()));
    } finally {
      FloatDomain.setPrecision(precision);
      FloatDomain.declarePrecisionBound(Double.NaN);
    }
  }

  // the root propagation of a cycle over three variables in range (and two 0/1 variables)
  private static boolean cycleConsistent(
      BiFunction<FloatVar[], IntVar[], List<Constraint>> cycle, double[] range) {
    Store store = new Store();
    FloatVar[] v = new FloatVar[3];
    for (int i = 0; i < 3; i++) {
      v[i] = new FloatVar(store, "x" + i, range[0], range[1]);
    }
    IntVar[] b = {new IntVar(store, "b0", 0, 1), new IntVar(store, "b1", 0, 1)};
    cycle.apply(v, b).forEach(store::impose);
    return assertTimeoutPreemptively(Duration.ofSeconds(20), () -> store.consistency());
  }

  private static void checkNoPointAccepted(Function<FloatVar, Constraint> f, double[] points) {
    for (double v : points) {
      Store store = new Store();
      FloatIntervalDomain d = new FloatIntervalDomain();
      for (double w : points) {
        d.unionAdapt(w, w);
      }
      FloatVar x = new FloatVar(store, "x", d);
      Constraint c = f.apply(x);
      store.impose(c);
      boolean accepted = store.consistency();
      if (accepted) {
        store.setLevel(1);
        try {
          x.domain.in(1, x, v, v);
          accepted = store.consistency();
        } catch (FailException _) {
          accepted = false;
        }
      }
      assertThat(accepted).as("%s at %s", c, v).isFalse();
    }
  }

  @Test
  void testEquationSystemRejectsAFunctionDefinedTwice() {
    // f = x - y and f = x * y define f twice; Derivative ended the whole JVM with System.exit(0)
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1, 1);
    FloatVar y = new FloatVar(store, "y", -1, 1);
    FloatVar f = new FloatVar(store, "f", -1, 1);
    store.impose(new LinearFloat(new FloatVar[] {x, y, f}, new double[] {1, -1, -1}, "==", 0));
    store.impose(new PmulQeqR(x, y, f));
    assertThatThrownBy(
            () -> new EquationSystem(store, new FloatVar[] {f, f}, new FloatVar[] {x, y}))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testEquationSystemRejectsNonSquareSystem() {
    Store store = new Store();
    FloatVar x0 = new FloatVar(store, "x0", -1, 1);
    FloatVar x1 = new FloatVar(store, "x1", -1, 1);
    FloatVar f = new FloatVar(store, "f", 0, 0);
    store.impose(new PmulQeqR(x0, x1, f));

    // one equation in two variables threw ArrayIndexOutOfBoundsException in impose
    assertThatThrownBy(() -> new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x0, x1}))
        .isInstanceOf(IllegalArgumentException.class);
  }

  /**
   * With a minimization step, every node explored after a solution of cost c must already have the
   * cost bounded by c - step, as in JaCoP 4.10; a bound of the float just below c explores many
   * more nodes for the same solutions.
   */
  @Test
  void minimizationWithStepBoundsTheCostByTheStep() {
    double step = 0.5;
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-3);
    FloatDomain.setStep(step);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0.0, 10.0);
      FloatVar y = new FloatVar(store, "y", 0.0, 100.0);
      store.impose(new PmulQeqR(x, x, y));
      store.impose(new PgtC(y, 2.0));

      DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
      SplitSelectFloat<FloatVar> select = new SplitSelectFloat<>(store, new FloatVar[] {x}, null);
      select.leftFirst = false;
      search.setPrintInfo(false);
      search.getSolutionListener().recordSolutions(false);
      List<String> violations = new ArrayList<>();
      search.setConsistencyListener(
          new ConsistencyListener() {
            @Override
            public boolean executeAfterConsistency(boolean consistent) {
              double best = search.getCostValueFloat();
              if (consistent && best < Double.MAX_VALUE && x.max() > best - step) {
                violations.add("x=" + x.dom() + " best=" + best);
              }
              return consistent;
            }

            @Override
            public void setChildrenListeners(ConsistencyListener[] children) {
              // the test listener has no children
            }

            @Override
            public void setChildrenListeners(ConsistencyListener child) {
              // the test listener has no children
            }
          });

      assertThat(search.labeling(store, select, x)).isTrue();
      assertThat(search.getSolutionListener().solutionsNo()).isGreaterThan(1);
      assertThat(violations).isEmpty();
    } finally {
      FloatDomain.setStep(0.0);
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * P = P always holds and P != P never does, also for a box that is only ground within the
   * precision.
   */
  @Test
  void equalityOfAVariableWithItselfIsDecided() {
    for (boolean equal : new boolean[] {true, false}) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 1.0, 2.0);
      IntVar b = new IntVar(store, "b", 0, 1);
      store.impose(new Reified(equal ? new PeqQ(x, x) : new PneqQ(x, x), b));
      assertThat(store.consistency()).isTrue();
      assertThat(b.singleton(equal ? 1 : 0)).as("b of %s", equal ? "x = x" : "x != x").isTrue();

      Store wrong = new Store();
      FloatVar y = new FloatVar(wrong, "y", 1.0, 1.0 + 1e-12);
      IntVar c = new IntVar(wrong, "c", equal ? 0 : 1, equal ? 0 : 1);
      wrong.impose(new Reified(equal ? new PeqQ(y, y) : new PneqQ(y, y), c));
      assertThat(wrong.consistency()).as("%s with c = %s", equal ? "y = y" : "y != y", c).isFalse();
    }
  }

  /** Ground p and check that r = f(p) is pruned to f(p) within the float precision. */
  private static void checkInverse(
      BiFunction<FloatVar, FloatVar, Constraint> build, DoubleUnaryOperator f, double[] points) {
    for (double x : points) {
      Store store = new Store();
      FloatVar p = new FloatVar(store, "p", x, x);
      FloatVar r = new FloatVar(store, "r", -10, 10);
      store.impose(build.apply(p, r));

      assertThat(store.consistency()).as("%s at %s", build.apply(p, r), x).isTrue();
      assertThat(r.min()).as("r min at %s", x).isCloseTo(f.applyAsDouble(x), offset(1e-9));
      assertThat(r.max()).as("r max at %s", x).isCloseTo(f.applyAsDouble(x), offset(1e-9));
    }
  }

  private static boolean groundInverse(
      BiFunction<FloatVar, FloatVar, Constraint> build, double x, double y) {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", x, x);
    FloatVar r = new FloatVar(store, "r", y, y);
    try {
      store.impose(build.apply(p, r));
      return store.consistency();
    } catch (FailException _) {
      return false;
    }
  }

  /**
   * f(x) = x with one variable for both arguments: sin, asin, atan, sinh, tanh (and so asinh and
   * atanh) have the single solution 0, cosh none, and tan only 0 between its poles at -PI/2 and
   * PI/2. Propagation shrank the bounds towards 0 by about x^3 per pass, so sinh and tanh did not
   * return and the others left a search that failed millions of times without reaching 0.
   */
  @Test
  void functionOfItselfKeepsItsExactSolutions() {
    List<Function<FloatVar, Constraint>> zeroOnly =
        List.of(
            x -> new SinPeqR(x, x),
            x -> new AsinPeqR(x, x),
            x -> new AtanPeqR(x, x),
            x -> new HyperbolicPeqR(x, HyperbolicPeqR.Function.SINH, x),
            x -> new HyperbolicPeqR(x, HyperbolicPeqR.Function.TANH, x));
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          for (Function<FloatVar, Constraint> build : zeroOnly) {
            Store store = new Store();
            FloatVar x = new FloatVar(store, "x", -10, 10);
            Constraint c = build.apply(x);
            store.impose(c);
            assertThat(store.consistency()).as("%s", c).isTrue();
            assertThat(x.min() == 0.0 && x.max() == 0.0).as("%s", c).isTrue();

            Store away = new Store();
            FloatVar y = new FloatVar(away, "y", 1e-9, 1);
            away.impose(build.apply(y));
            assertThat(away.consistency()).as("%s without 0", c).isFalse();
          }

          Store store = new Store();
          FloatVar x = new FloatVar(store, "x", -10, 10);
          store.impose(new HyperbolicPeqR(x, HyperbolicPeqR.Function.COSH, x));
          assertThat(store.consistency()).as("cosh(x) = x").isFalse();

          store = new Store();
          x = new FloatVar(store, "x", -1.5, 1.5);
          store.impose(new TanPeqR(x, x));
          assertThat(store.consistency()).isTrue();
          assertThat(x.min() == 0.0 && x.max() == 0.0).as("tan(x) = x: %s", x).isTrue();

          store = new Store();
          x = new FloatVar(store, "x", 4, 5);
          store.impose(new TanPeqR(x, x));
          assertThat(store.consistency()).isTrue();
          assertThat(x.min() <= 4.4934094579091 && x.max() >= 4.4934094579090)
              .as("tan(x) = x: %s", x)
              .isTrue();
        });
  }

  /**
   * With the index fixed and the value a singleton interval that is not a point, the list variable
   * at the index was set to the lower end of the value, outside its domain [9.5, 9.6]: a failure
   * although 9.5 is in both.
   */
  @Test
  void elementFloatVariableKeepsTheWholeSingletonValue() {
    Store store = new Store();
    IntVar index = new IntVar(store, "i", 1, 1);
    FloatVar first = new FloatVar(store, "f1", 9.5, 9.6);
    FloatVar second = new FloatVar(store, "f2", 0, 1);
    FloatVar value = new FloatVar(store, "v", Math.nextDown(9.5), 9.5);
    store.impose(new ElementFloatVariable(index, new FloatVar[] {first, second}, value));
    assertThat(store.consistency()).isTrue();
    assertThat(first.min() == 9.5 && value.max() == 9.5).as("%s %s", first, value).isTrue();
  }

  /**
   * A divisor narrower than the precision around 0 is not 0: x / y = z with x = 3e-4, y = 5e-5 and
   * z = 6 holds, but with precision 1e-3 the domain of y, -2e-4..4e-4, counted as the value 0 and
   * the division failed (FlatZinc float_div under float_search precision 0.001 claimed
   * UNSATISFIABLE).
   */
  @Test
  void divisionByASingletonAroundZeroKeepsItsSolutions() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-3);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", -1e-4, 5e-4);
      FloatVar y = new FloatVar(store, "y", -2e-4, 4e-4);
      FloatVar z = new FloatVar(store, "z", 5, 7);
      store.impose(new PdivQeqR(x, y, z));
      assertThat(store.consistency()).isTrue();
      assertThat(x.dom().contains(3e-4) && y.dom().contains(5e-5) && z.dom().contains(6))
          .as("%s %s %s", x, y, z)
          .isTrue();
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * The logarithm of the smallest subnormal, -744.44, bounds ln(x) from below: the bound one step
   * outside x was 0, and ln(x) kept its whole lower range. x^y = exp(y * ln(x)) with x = 4.9e-324
   * and y in 0.001..0.002 is in 0.22..0.48, but z = x^y &lt;= 0.1 was consistent and FlatZinc
   * float_pow printed z = 2.9e-12.
   */
  @Test
  void logarithmOfTheSmallestSubnormalIsBounded() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", Double.MIN_VALUE, Double.MIN_VALUE);
    FloatVar y = new FloatVar(store, "y", 0.001, 0.002);
    FloatVar lnX = new FloatVar(store, "lnX", -1e150, 1e150);
    FloatVar product = new FloatVar(store, "product", -1e150, 1e150);
    FloatVar z = new FloatVar(store, "z", 0, 0.1);
    store.impose(new LnPeqR(x, lnX));
    store.impose(new PmulQeqR(lnX, y, product));
    store.impose(new ExpPeqR(product, z));
    assertThat(store.consistency()).as("%s %s %s", lnX, product, z).isFalse();
  }

  /**
   * A singleton interval that contains a pole of tan is not the pole: with precision 0.1, x in
   * -4.75..-4.65 holds the pole -3 PI / 2 and the solution x = -4.68, tan(x) = -30.8, but TanPeqR
   * failed (FlatZinc float_tan under float_search precision 0.1 claimed UNSATISFIABLE).
   */
  @Test
  void tanOfASingletonAroundAPoleKeepsItsSolutions() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(0.1);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", -4.75, -4.65);
      FloatVar y = new FloatVar(store, "y", -40, -30);
      store.impose(new TanPeqR(x, y));
      assertThat(store.consistency()).isTrue();
      assertThat(x.dom().contains(-4.68) && y.dom().contains(Math.tan(-4.68)))
          .as("%s %s", x, y)
          .isTrue();
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * Splitting a domain whose bounds add up beyond Double.MAX_VALUE: the middle (min + max) / 2 was
   * infinite, the choice x &lt; Infinity narrowed nothing and the search recursed until a
   * StackOverflowError.
   */
  @Test
  void splitOfADomainNearTheLargestDoubleNarrowsIt() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 1.0e308, 1.7e308);
    DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
    SplitSelectFloat<FloatVar> select = new SplitSelectFloat<>(store, new FloatVar[] {x}, null);
    search.setPrintInfo(false);
    assertThat(search.labeling(store, select)).isTrue();
    assertThat(x.min() >= 1.0e308 && x.max() <= 1.7e308).as("%s", x).isTrue();
  }

  /** A singleton near the largest double is printed as its value, not as Infinity. */
  @Test
  void singletonNearTheLargestDoubleIsPrintedAsItsValue() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 1.7e308, 1.7e308);
    FloatVar y = new FloatVar(store, "y", -1.7e308, -1.7e308);
    assertThat(x + " " + y).isEqualTo("x = 1.7E308 y = -1.7E308");
  }

  /**
   * Reified(PneqQ, b) with b = 0 (rewritten to p = q) is woken by a bound of q before q is ground,
   * so p follows it.
   */
  @Test
  void reifiedPneqQKeepsPEqualToQWhenFalse() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", -6.5, 44.8);
    FloatVar q = new FloatVar(store, "q", -0.25, 0.5);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new PneqQ(p, q), b));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    b.domain.in(1, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(p.max()).isEqualTo(0.5);
    store.setLevel(2);
    q.domain.in(2, q, -0.25, 0.125);
    assertThat(store.consistency()).isTrue();
    assertThat(p.max()).isEqualTo(0.125);
  }

  /**
   * An imposed LinearFloat decides satisfied() and notSatisfied() on the domains, not on lookahead
   * bounds of its tree that a pruning which does not tighten a node leaves behind.
   */
  @Test
  void linearFloatIsNeitherSatisfiedNorViolatedWhileItsDomainsAreWide() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1.8780677374266989E300, -1.8606912395141863E300);
    FloatVar y = new FloatVar(store, "y", -8.221777502660739E300, -7.597346940295383E300);
    FloatVar z = new FloatVar(store, "z", -1.671906474190407E301, 5.323658782343591E301);
    LinearFloat c = new LinearFloat(new FloatVar[] {x, y, z}, new double[] {1, 1, -1}, "==", 0);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    // x + y - z ranges over about [-8e299, 8e299]
    assertThat(c.satisfied()).isFalse();
    assertThat(c.notSatisfied()).isFalse();

    store = new Store();
    x = new FloatVar(store, "x", 2.3030640102294456E18, 2.305905814307228E18);
    y = new FloatVar(store, "y", -6.010757219254396E300, -6.010431060653899E300);
    z = new FloatVar(store, "z", -2.372857391164876E301, -6.010431060653899E300);
    c = new LinearFloat(new FloatVar[] {x, y, z}, new double[] {1, 1, -1}, "==", 0);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    // z = x + y has solutions with y inside its interval
    assertThat(c.notSatisfied()).isFalse();
  }

  /**
   * Optimize bisects the cost: when the lower half of the cost had no solution, the other branch
   * imposed the negation of the choice next to the choice itself, failed at once, and minimize
   * returned false with a cost that was not the least: z = x * x - 3 * x - 1 over [1, 5] is least,
   * -3.25, at x = 1.5, and the first solution, x = 1, costs -3.
   */
  @Test
  void floatOptimizeSearchesTheCostsAboveAChoiceWithoutSolution() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-6);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 1, 5);
      FloatVar v = new FloatVar(store, "v", -1e6, 1e6);
      FloatVar z = new FloatVar(store, "z", -1e6, 1e6);
      store.impose(new PmulQeqR(x, x, v));
      store.impose(new LinearFloat(new FloatVar[] {z, v, x}, new double[] {-1, 1, -3}, "==", 1));
      DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
      SplitSelectFloat<FloatVar> select = new SplitSelectFloat<>(store, new FloatVar[] {x}, null);
      org.jacop.floats.search.Optimize<FloatVar> optimize =
          new org.jacop.floats.search.Optimize<>(store, search, select, z);
      assertThat(optimize.minimize()).isTrue();
      assertThat(optimize.getFinalCost().min()).isCloseTo(-3.25, offset(1e-4));
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * A float variable narrower than the precision is a singleton, but propagation can still narrow
   * it; a constraint imposed during search on such variables was not attached to them and never ran
   * again. Under a reification fixed to false and rewritten to the negated row, q5 of the float
   * fuzz printed rb = false on a box where the row held everywhere.
   */
  @Test
  void constraintImposedOnFloatsWithinPrecisionRunsWhenTheyNarrow() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 5e-12);
    FloatVar y = new FloatVar(store, "y", 0, 5e-12);
    assertThat(x.singleton()).isTrue();
    store.setLevel(1);
    store.impose(new PlteqQ(x, y));
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    y.domain.inMax(2, y, 1e-12);
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isLessThanOrEqualTo(1e-12);
  }

  /**
   * A disequality of floats within the precision of each other fails, as its notSatisfied() and the
   * satisfied() of the equality say: under a reification of float_lin_eq rewritten to the negated
   * row once rb = false, the row only removed exact points and the search accepted a box on which
   * the equality holds with rb = false.
   */
  @Test
  void floatDisequalitiesWithinPrecisionFail() {
    List<BiFunction<FloatVar, FloatVar, Constraint>> cases =
        List.of(
            (x, y) -> new LinearFloat(new FloatVar[] {x, y}, new double[] {1, -1}, "!=", 0),
            PneqQ::new,
            (x, y) -> new PneqC(x, 1.0),
            (x, y) -> new Not(new PeqC(x, 1.0)),
            (x, y) ->
                new Not(new LinearFloat(new FloatVar[] {x, y}, new double[] {1, -1}, "==", 0)));
    for (BiFunction<FloatVar, FloatVar, Constraint> make : cases) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 1 - 1e-12, 1 + 1e-12);
      FloatVar y = new FloatVar(store, "y", 1 - 1e-12, 1 + 1e-12);
      Constraint c = make.apply(x, y);
      assertThat(((PrimitiveConstraint) c).notSatisfied()).as(c.toString()).isTrue();
      store.impose(c);
      assertThat(store.consistency()).as(c.toString()).isFalse();
    }
  }

  /**
   * Rows on one line with opposite directions, one strict, have no common point, but bounds
   * propagation moved the bounds by a few ulps per pass and needed about one pass per float of the
   * width: y0 + 0.5 y1 >= 6.5 with y0 + 0.5 y1 < 6.5 ran for 10^7 propagations without an end after
   * the first split, and so did x < y with y <= x. Propagation now stops the small steps.
   */
  @Test
  void slowlyConvergingFloatRowsReachAFixpoint() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          Store store = new Store();
          FloatVar y0 = new FloatVar(store, "y0", -2.5, 1.75);
          FloatVar y1 = new FloatVar(store, "y1", -100, 100);
          FloatVar[] ys = {y0, y1};
          store.impose(new LinearFloat(ys, new double[] {-1, -0.5}, "<=", -6.5));
          store.impose(new LinearFloat(ys, new double[] {1, 0.5}, "<", 6.5));
          assertThat(store.consistency()).isTrue();
          store.setLevel(1);
          store.impose(new PgtC(y0, (y0.min() + y0.max()) / 2));
          store.consistency();

          store = new Store();
          FloatVar x = new FloatVar(store, "x", 0, 1);
          FloatVar y = new FloatVar(store, "y", 0, 1);
          store.impose(new PltQ(x, y));
          store.impose(new PlteqQ(y, x));
          store.consistency();
        });
  }

  /**
   * A float row whose weighted sum overflows to infinity at one bound was taken for a single value:
   * FloatInterval.singleton() compared the infinite width with the epsilon of the infinite bound.
   * So -10 x + 2 y - z == 0 with z down to -MAX_VALUE was satisfied, and its reification set b to
   * 1, although x = -4.72, y = -1.57, z = 104.7 gives -60.6.
   */
  @Test
  void floatRowWithAnOverflowingSumIsNotEntailed() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -10.000000000000007, -4.7218087986801915);
    FloatVar y = new FloatVar(store, "y", -9.2843687238204, -1.5707963267948966);
    FloatVar z = new FloatVar(store, "z", -Double.MAX_VALUE, 104.70427976612922);
    IntVar b = new IntVar(store, "b", 0, 1);
    LinearFloat row = new LinearFloat(new FloatVar[] {x, y, z}, new double[] {-10, 2, -1}, "==", 0);
    assertThat(row.satisfied()).isFalse();
    store.impose(new Reified(row, b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.min()).isZero();
    assertThat(b.max()).isOne();
  }

  /**
   * The nodes of a float row started at MIN_FLOAT..MAX_FLOAT, so a weighted sum beyond the largest
   * double was clamped to it and the other variables were pruned from the clamped sum: with y fixed
   * to -MAX_VALUE, -1e150 x - y != 0 fixed x to about 1e-308 although x = -2.4e106 is a solution,
   * the negation of -1e9 x - y == 0 failed at x = -1e-100, and the negation of a row with large
   * terms removed z = -MAX_VALUE.
   */
  @Test
  void floatRowSumBeyondTheLargestDoubleKeepsSolutions() {
    double max = Double.MAX_VALUE;
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -4.343901251200479E106, 2.2250738585072014E-308);
    FloatVar y = new FloatVar(store, "y", -max, 9.640798620775038E124);
    store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {-1e150, -1}, "!=", 0));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    y.domain.in(store.level, y, -max, -max);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-4.343901251200479E106);

    store = new Store();
    x = new FloatVar(store, "x", -1e-100, -1e-100);
    y = new FloatVar(store, "y", -max, 1e-91);
    store.impose(new Not(new LinearFloat(new FloatVar[] {x, y}, new double[] {-1e9, -1}, "==", 0)));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    y.domain.in(store.level, y, -max, -max);
    assertThat(store.consistency()).isTrue();

    store = new Store();
    FloatVar[] v = {
      new FloatVar(store, "v0", -4.157737095510138, -4.157737095501539),
      new FloatVar(store, "v1", -3.1373236058101006E297, -3.137323605785614E297),
      new FloatVar(store, "v2", -max, 10.000000000000002)
    };
    FloatVar s = new FloatVar(store, "s", -6.274647211620201E297, -6.2746472116202E297);
    store.impose(
        new Not(
            new LinearFloat(
                v, new double[] {1.0000000000000002E150, 1.9999999999999998, -1}, "==", s)));
    assertThat(store.consistency()).isTrue();
    assertThat(v[2].min()).isEqualTo(-max);
  }

  /**
   * ExpPeqR threw InternalException("Floating-point overflow") when p reached ln(MAX_VALUE), about
   * 709.78: exp of the step above the bound overflows. exp(p) = q with p in 5..1e20 and q in
   * 148.4..MAX_VALUE has the solution p = 5; so has ln(p) = q with p up to MAX_VALUE.
   */
  @Test
  void expAndLnNearTheLargestDoubleDoNotThrow() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 5, 1e20);
    FloatVar q = new FloatVar(store, "q", 148.41315910257657, Double.MAX_VALUE);
    store.impose(new ExpPeqR(p, q));
    assertThat(store.consistency()).isTrue();
    assertThat(p.min()).isLessThanOrEqualTo(5.0);
    assertThat(p.max()).isGreaterThanOrEqualTo(709.78);
    assertThat(q.max()).isEqualTo(Double.MAX_VALUE);

    store = new Store();
    p = new FloatVar(store, "p", 5.824225568757864, Double.MAX_VALUE);
    q = new FloatVar(store, "q", -Double.MAX_VALUE, 5.84567353846094E270);
    store.impose(new LnPeqR(p, q));
    assertThat(store.consistency()).isTrue();
    assertThat(p.max()).isEqualTo(Double.MAX_VALUE);

    store = new Store();
    p = new FloatVar(store, "p", 710, 720);
    q = new FloatVar(store, "q", 0, Double.MAX_VALUE);
    store.impose(new ExpPeqR(p, q));
    assertThat(store.consistency()).isFalse();
  }

  /**
   * A fixed variable of a float row moved into the constant when its product looked exact, but the
   * fused multiply-add cannot see the error of a product in the subnormal range: 0.5 x + 1e-300 y
   * <= 2 MIN_VALUE with x = 3 MIN_VALUE became 1e-300 y <= 0 and removed y = 1e-30, a solution.
   */
  @Test
  void floatRowKeepsASubnormalProductOfAFixedVariable() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 3 * Double.MIN_VALUE, 3 * Double.MIN_VALUE);
    FloatVar y = new FloatVar(store, "y", -1, 1);
    store.impose(
        new LinearFloat(
            new FloatVar[] {x, y}, new double[] {0.5, 1e-300}, "<=", 2 * Double.MIN_VALUE));
    assertThat(store.consistency()).isTrue();
    assertThat(y.max()).isGreaterThanOrEqualTo(1e-30);
  }

  /**
   * A float row whose weighted sum may pass the largest double threw an ArithmeticException when
   * posted, so float_lin_eq([1e200, 1.0], [x, y], 0.0) ended without a status although x = y = 0 is
   * a solution. Posting it needs the row to stay sound beyond MAX_VALUE: a strict bound one step
   * above MAX_VALUE is infinite, which pruned the other terms to their maximum, and a term beyond
   * MAX_VALUE is only bounded by it, so the relation is checked on the exact sum as well.
   */
  @Test
  void floatRowWhoseSumPassesTheLargestDouble() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1e150, 1e150);
    FloatVar y = new FloatVar(store, "y", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {1e200, 1}, "==", 0));
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isLessThan(1.1e-50);
    store.setLevel(1);
    x.domain.in(1, x, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isLessThanOrEqualTo(0.0);
    assertThat(y.max()).isGreaterThanOrEqualTo(0.0);

    // a term beyond MAX_VALUE still lets the other terms be pruned by the relation
    store = new Store();
    x = new FloatVar(store, "x", -1e150, 1e150);
    y = new FloatVar(store, "y", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {-1, -1e180}, "<=", -1e301));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isGreaterThan(9e120);

    // x - y > MAX_VALUE holds for x = 2.87e307 and y = -1.7976931348623155e308
    store = new Store();
    x = new FloatVar(store, "x", -14.662553287454251, Double.MAX_VALUE);
    y = new FloatVar(store, "y", -Double.MAX_VALUE, -1.7976931348623155e308);
    store.impose(
        new Not(
            new LinearFloat(new FloatVar[] {x, y}, new double[] {1, -1}, "<=", Double.MAX_VALUE)));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(2.8660579142722413e307);

    // 1e301 x + 8.45e270 y is about -1e451 for x = -1e150 and y = 2.13e37, not -4.29e301
    store = new Store();
    x = new FloatVar(store, "x", -1e150, 10);
    y = new FloatVar(store, "y", -1.2676506002282294e30, 1e100);
    store.impose(
        new LinearFloat(
            new FloatVar[] {y, x},
            new double[] {8.452712498170644e270, 1.0715086071862673e301},
            "==",
            -4.2860344287450693e301));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x.domain.in(1, x, -1e150, -1e150);
    y.domain.in(1, y, 2.1267642861956253e37, 2.1267642861956253e37);
    assertThat(store.consistency()).isFalse();
  }

  // a row of decimal constants holds on x = y = 1 for 0.1 x + 0.2 y rel 0.3 as in decimals,
  // although 0.1 + 0.2 != 0.3 in doubles; its copy is widened too, and a row of doubles is not
  @Test
  void aRowOfDecimalConstantsDecidesTheDecimalRelation() {
    String[] relations = {"==", "<=", ">=", "<", ">", "!="};
    boolean[] holds = {true, true, true, false, false, false};
    for (int copy = 0; copy < 2; copy++) {
      for (int r = 0; r < relations.length; r++) {
        Store store = new Store();
        FloatVar x = new FloatVar(store, "x", -2, 2);
        FloatVar y = new FloatVar(store, "y", -2, 2);
        LinearFloat row =
            new LinearFloat(
                new FloatVar[] {x, y}, new double[] {0.1, 0.2}, relations[r], 0.3, true);
        if (copy == 1) {
          row =
              row.copy(
                  new VarMap() {
                    @Override
                    public Store target() {
                      return store;
                    }

                    @Override
                    public <V extends Var> V get(V v) {
                      return v;
                    }
                  });
        }
        store.impose(row);
        assertThat(store.consistency()).isTrue();
        store.setLevel(1);
        x.domain.in(1, x, 1, 1);
        y.domain.in(1, y, 1, 1);
        assertThat(store.consistency()).as(relations[r] + " copy " + copy).isEqualTo(holds[r]);
      }
    }
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 1, 1);
    FloatVar y = new FloatVar(store, "y", -2, 2);
    store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {0.1, 0.2}, "==", 0.3));
    store.setLevel(1);
    y.domain.in(1, y, 1, 1);
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void linearFloatMadeAboveTheRootIsImposedAfterThatLevelIsRemoved() {
    // made at level 1 (its trailed imposed flag got its first value there) and imposed at the root
    // once level 1 was removed: the flag had no value left and the impose threw
    // ArrayIndexOutOfBoundsException
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 4);
    FloatVar y = new FloatVar(store, "y", 0, 4);
    store.setLevel(1);
    LinearFloat c = new LinearFloat(new FloatVar[] {x, y}, new double[] {1, 2}, "==", 4);
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(y.max()).isEqualTo(2, offset(1e-9));
    store.setLevel(1);
    x.domain.in(1, x, 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(1, offset(1e-9));
    assertThat(y.max()).isEqualTo(1, offset(1e-9));
  }

  /**
   * A constraint removed from a float variable and imposed again was not attached to it again while
   * another constraint stayed on the variable: the removed one was still in the variable's array,
   * past the constraints to evaluate, and counted as imposed, so later changes of the variable did
   * not wake it: x = 1 left y at 0..4.
   */
  @Test
  void floatConstraintImposedAgainAfterItsRemovalIsWokenByTheVariable() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 4);
    FloatVar y = new FloatVar(store, "y", 0, 4);
    FloatVar z = new FloatVar(store, "z", 0, 4);
    PeqQ equal = new PeqQ(x, y);
    store.impose(equal);
    store.impose(new PeqQ(x, z));
    assertThat(store.consistency()).isTrue();
    equal.removeConstraint();
    store.clearEntailed(equal);
    equal.impose(store);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x.domain.in(1, x, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(y.max()).isEqualTo(1, offset(1e-9));
  }

  /**
   * A search constraint removed from a float variable and put on it again was not attached: the
   * removed one stayed in the variable's list past the constraints to evaluate and counted as
   * attached, so x = 2 was accepted with y = 1 under x = y.
   */
  @Test
  void searchConstraintPutAgainAfterItsRemovalIsWokenByTheVariable() {
    for (boolean backtrack : new boolean[] {false, true}) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0, 4);
      FloatVar y = new FloatVar(store, "y", 1, 1);
      PeqQ c = new PeqQ(x, y);
      store.setLevel(1);
      if (backtrack) {
        x.domain.in(1, x, 0, 3);
        store.setLevel(2);
        x.domain.in(2, x, 0, 2);
        x.putSearchConstraint(c);
        store.removeLevel(2);
        store.setLevel(1);
      } else {
        x.putSearchConstraint(c);
        x.removeConstraint(c);
      }
      x.putSearchConstraint(c);
      x.domain.in(1, x, 2, 2);
      assertThat(store.consistency()).as("backtrack " + backtrack).isFalse();
    }
  }

  /**
   * A search constraint put on a domain of a deeper level that shared its list with the domain
   * below grew that list in place, and a removal then swapped the new constraint into the part the
   * domain below evaluates: after the backtrack x = y was detached and x = 2 accepted with y = 1.
   */
  @Test
  void searchConstraintsOfTheLevelBelowSurviveAPutAndARemovalAbove() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 4);
    FloatVar y = new FloatVar(store, "y", 1, 1);
    FloatVar z = new FloatVar(store, "z", -10, 10);
    PeqQ first = new PeqQ(x, y);
    PeqQ second = new PeqQ(x, z);
    store.setLevel(1);
    x.putSearchConstraint(first);
    store.setLevel(2);
    x.domain.in(2, x, 0, 3);
    x.putSearchConstraint(second);
    x.removeConstraint(first);
    store.removeLevel(2);
    store.setLevel(1);
    x.domain.in(1, x, 2, 2);
    assertThat(store.consistency()).isFalse();
  }

  /**
   * XeqP took an interval of p without an integer (a point within the precision too) as the two
   * integers around it and failed only once x was fixed: a float search at precision 0 on a p
   * between -6.2e-7 and -6.1e-7, wide by a widened FlatZinc constant, split it down to its single
   * doubles and timed out. Such an interval now fails at once.
   */
  @Test
  void xEqPFailsOnAnIntervalWithoutAnInteger() {
    double[][] intervals = {{0.2, 0.8}, {-6.2e-7, -6.1e-7}, {2.5, 2.5}};
    for (double[] p : intervals) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", -2, 3);
      FloatVar y = new FloatVar(store, "y", p[0], p[1]);
      store.impose(new XeqP(x, y));
      assertThat(store.consistency()).as(p[0] + ".." + p[1]).isFalse();
    }
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -2, 3);
    FloatVar y = new FloatVar(store, "y", 0.5, 1.5);
    store.impose(new XeqP(x, y));
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(1)).isTrue();
  }

  /**
   * A decimal exponent such as 0.3 is no double, and x^c on its double is off by |ln x| times the
   * rounding error, more than the one ulp PowPeqR allows: 1e10^0.3 = 1000 and 1e-100^0.1 = 1e-10
   * were refused. With the exponent interval of the doubles next to the decimal both hold, in both
   * directions, and an interval holding an integer is rejected.
   */
  @Test
  void powPeqRWithAnExponentIntervalHoldsThePowerOfTheDecimal() {
    double[][] cases = {
      {1e10, 0.3, 1000}, {1e-100, 0.1, 1e-10}, {1e100, 0.3, 1e30}, {1024, 0.1, 2}
    };
    for (double[] c : cases) {
      double low = Math.nextDown(c[1]);
      double high = Math.nextUp(c[1]);
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", c[0], c[0]);
      FloatVar r = new FloatVar(store, "r", c[2], c[2]);
      store.impose(new PowPeqR(x, low, high, r));
      assertThat(store.consistency()).as(c[0] + "^" + c[1]).isTrue();

      store = new Store();
      x = new FloatVar(store, "x", 0, 1e150);
      r = new FloatVar(store, "r", c[2], c[2]);
      store.impose(new PowPeqR(x, low, high, r));
      assertThat(store.consistency()).as(c[0] + "^" + c[1]).isTrue();
      assertThat(x.min() <= c[0] && c[0] <= x.max()).as(c[0] + "^" + c[1] + " " + x).isTrue();
    }
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 10);
    FloatVar r = new FloatVar(store, "r", 0, 10);
    assertThatThrownBy(() -> new PowPeqR(x, 1.0, Math.nextUp(1.0), r))
        .isInstanceOf(IllegalArgumentException.class);
  }

  /**
   * Optimize took a node whose cost it could not split further for a solution, even when the search
   * found none there, and then never searched the costs above the choice: z = x + 2 y with x + y >=
   * 1 over x in [-2, 0], y in [1, 4] is least, 2, at x = 0, y = 1, but minimize ended on 3.67. Such
   * a node, and the search after an infeasible root, also left a level open.
   */
  @Test
  void floatOptimizeSearchesOnWhenTheCostCannotBeSplit() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-4);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", -2, 0);
      FloatVar y = new FloatVar(store, "y", 1, 4);
      FloatVar xx = new FloatVar(store, "xx", -1e4, 1e4);
      FloatVar z = new FloatVar(store, "z", -1e4, 1e4);
      store.impose(new PmulQeqR(x, x, xx));
      store.impose(
          new LinearFloat(new FloatVar[] {xx, x, y, z}, new double[] {0, 1, 2, -1}, "==", 0));
      store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {1, 1}, ">=", 1));
      org.jacop.floats.search.Optimize<FloatVar> optimize =
          new org.jacop.floats.search.Optimize<>(
              store,
              new DepthFirstSearch<>(),
              new SplitSelectFloat<>(store, new FloatVar[] {x, y}, null),
              z);
      assertThat(optimize.minimize()).isTrue();
      assertThat(optimize.getFinalCost().min()).isCloseTo(2, offset(1e-2));
      assertThat(store.level).isZero();

      Store infeasible = new Store();
      FloatVar u = new FloatVar(infeasible, "u", 0, 1);
      FloatVar cost = new FloatVar(infeasible, "cost", 1, 1);
      infeasible.impose(new PgteqC(u, 2));
      org.jacop.floats.search.Optimize<FloatVar> none =
          new org.jacop.floats.search.Optimize<>(
              infeasible,
              new DepthFirstSearch<>(),
              new SplitSelectFloat<>(infeasible, new FloatVar[] {u}, null),
              cost);
      assertThat(none.minimize()).isFalse();
      assertThat(infeasible.level).isZero();
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * A priority search with a search after it keeps the bound of a float cost between the runs of
   * that search: the next value of the priority variable gave a worse solution than the best one
   * found, which was then reported as the optimum.
   */
  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchKeepsTheBoundOfAFloatCost() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 3);
    FloatVar fx = new FloatVar(store, "fx", -20, 20);
    FloatVar fy = new FloatVar(store, "fy", -20, 20);
    FloatVar cost = new FloatVar(store, "cost", -20, 20);
    store.impose(new XeqP(x, fx));
    store.impose(new XeqP(y, fy));
    store.impose(
        new LinearFloat(new FloatVar[] {cost, fx, fy}, new double[] {1, -1, -0.5}, "==", 0));
    DepthFirstSearch<IntVar> sx = new DepthFirstSearch<>();
    sx.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
    PrioritySearch<IntVar> ps =
        new PrioritySearch<>(new IntVar[] {x}, null, new DepthFirstSearch[] {sx});
    DepthFirstSearch<IntVar> sy = new DepthFirstSearch<>();
    sy.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
    ps.addChildSearch(sy);
    sx.setPrintInfo(false);
    ps.setPrintInfo(false);
    sy.setPrintInfo(false);
    List<Double> costs = new ArrayList<>();
    sy.setSolutionListener(
        new SimpleSolutionListener<>() {
          @Override
          public boolean executeAfterSolution(
              Search<IntVar> search, SelectChoicePoint<IntVar> select) {
            costs.add(cost.min());
            return super.executeAfterSolution(search, select);
          }
        });

    assertThat(ps.labeling(store, cost)).isTrue();
    assertThat(costs).containsExactly(1.5, 1.0, 0.5, 0.0);
  }

  /**
   * Optimize took a search stopped by its node limit for a refutation of the cost interval and
   * searched on, where the search stopped at once again: minimize() returned false although it had
   * found a solution (cost 3.67 with 16 to 40 nodes) and getFinalCost() held it.
   */
  @Test
  void floatOptimizeReportsTheSolutionItFoundBeforeItsSearchWasCut() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-4);
    try {
      for (int nodes = 1; nodes <= 40; nodes++) {
        Store store = new Store();
        FloatVar x = new FloatVar(store, "x", -2, 0);
        FloatVar y = new FloatVar(store, "y", 1, 4);
        FloatVar xx = new FloatVar(store, "xx", -1e4, 1e4);
        FloatVar z = new FloatVar(store, "z", -1e4, 1e4);
        store.impose(new PmulQeqR(x, x, xx));
        store.impose(
            new LinearFloat(new FloatVar[] {xx, x, y, z}, new double[] {0, 1, 2, -1}, "==", 0));
        store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {1, 1}, ">=", 1));
        DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
        search.setNodesOut(nodes);
        org.jacop.floats.search.Optimize<FloatVar> optimize =
            new org.jacop.floats.search.Optimize<>(
                store, search, new SplitSelectFloat<>(store, new FloatVar[] {x, y}, null), z);
        boolean found = optimize.minimize();
        assertThat(found).as("%d nodes", nodes).isEqualTo(optimize.getFinalCost() != null);
        assertThat(store.level).as("%d nodes", nodes).isZero();
      }
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * A second minimize() on the same Optimize answered true with the cost of the first one when the
   * store had no solution any more, and took the solution of the first call for one of the store as
   * it is now when its cost lay in the cost domain.
   */
  @Test
  void floatOptimizeForgetsTheSolutionOfAnEarlierCall() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-4);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0, 10);
      FloatVar y = new FloatVar(store, "y", 0, 10);
      FloatVar c = new FloatVar(store, "c", -100, 100);
      store.impose(new PplusQeqR(x, y, c));
      DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
      SplitSelectFloat<FloatVar> select =
          new SplitSelectFloat<>(store, new FloatVar[] {x, y}, null);
      org.jacop.floats.search.Optimize<FloatVar> optimize =
          new org.jacop.floats.search.Optimize<>(store, search, select, c);
      assertThat(optimize.minimize()).isTrue();
      assertThat(optimize.getFinalCost().min()).isCloseTo(0, offset(1e-3));
      store.impose(new PgteqC(x, 5.0));
      assertThat(optimize.minimize()).isTrue();
      assertThat(optimize.getFinalCost().min()).isCloseTo(5, offset(1e-3));
      store.impose(new PgteqC(y, 11.0));
      assertThat(optimize.minimize()).isFalse();
      assertThat(optimize.getFinalCost()).isNull();
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * Optimize replaced the solution listener of its search, so a child listener the caller had set
   * was never called, and a select other than a SplitSelectFloat, such as one over the integer
   * variables of a float cost, was a ClassCastException.
   */
  @Test
  void floatOptimizeKeepsTheListenersOfItsSearchAndTakesAnySelect() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-4);
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0, 10);
      FloatVar y = new FloatVar(store, "y", 0, 10);
      FloatVar c = new FloatVar(store, "c", -100, 100);
      store.impose(new PplusQeqR(x, y, c));
      DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
      int[] calls = {0};
      search
          .getSolutionListener()
          .setChildrenListeners(
              new SimpleSolutionListener<FloatVar>() {
                @Override
                public boolean executeAfterSolution(
                    Search<FloatVar> s, SelectChoicePoint<FloatVar> select) {
                  calls[0]++;
                  return super.executeAfterSolution(s, select);
                }
              });
      SplitSelectFloat<FloatVar> select =
          new SplitSelectFloat<>(store, new FloatVar[] {x, y}, null);
      org.jacop.floats.search.Optimize<FloatVar> optimize =
          new org.jacop.floats.search.Optimize<>(store, search, select, c);
      assertThat(optimize.minimize()).isTrue();
      assertThat(optimize.getFinalCost().min()).isCloseTo(0, offset(1e-3));
      assertThat(calls[0]).isPositive();

      Store ints = new Store();
      IntVar i = new IntVar(ints, "i", 2, 5);
      FloatVar f = new FloatVar(ints, "f", -10, 10);
      ints.impose(new XeqP(i, f));
      org.jacop.floats.search.Optimize<IntVar> overInts =
          new org.jacop.floats.search.Optimize<>(
              ints,
              new DepthFirstSearch<>(),
              new SimpleSelect<>(new IntVar[] {i}, null, new IndomainMax<>()),
              f);
      assertThat(overInts.minimize()).isTrue();
      assertThat(overInts.getFinalCost().min()).isCloseTo(2, offset(1e-3));
      assertThat(overInts.getFinalVarValues()[0].min()).isEqualTo(2);
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * f0 = -5.5 x0^2 x1 - 20.8828125 and f1 = 1.5 x0 x1 - 1.09375 x1 - 8.34375 vanish at (-1.125,
   * -3). No row order of the Jacobian is diagonally dominant, so Gauss-Seidel preconditions it with
   * the inverse of its midpoint, which multiplied A from the right and b from the left and removed
   * the root.
   */
  @Test
  void equationSystemKeepsTheRootOfAPreconditionedJacobian() {
    Store store = new Store();
    FloatVar x0 = new FloatVar(store, "x0", -1.137657234224151, -0.9958612298625037);
    FloatVar x1 = new FloatVar(store, "x1", -3.0246780338325094, -2.9405619513415995);
    FloatVar squared = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(x0, x0, squared));
    FloatVar cubic = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(squared, x1, cubic));
    FloatVar f0 = new FloatVar(store, "f0", -1e150, 1e150);
    store.impose(
        new LinearFloat(new FloatVar[] {cubic, f0}, new double[] {-5.5, -1}, "==", 20.8828125));
    FloatVar product = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(x1, x0, product));
    FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
    store.impose(
        new LinearFloat(
            new FloatVar[] {x1, product, f1}, new double[] {-1.09375, 1.5, -1}, "==", 8.34375));

    store.impose(new EquationSystem(store, new FloatVar[] {f0, f1}, new FloatVar[] {x0, x1}));

    assertThat(store.consistency()).isTrue();
    assertThat(x0.min()).isLessThanOrEqualTo(-1.125);
    assertThat(x0.max()).isGreaterThanOrEqualTo(-1.125);
    assertThat(x1.min()).isLessThanOrEqualTo(-3.0);
    assertThat(x1.max()).isGreaterThanOrEqualTo(-3.0);
  }

  /**
   * f0 = -11 x0 - 5.5 and f1 = -x1 - 1032192.5 x0 - 516096.2783203125 vanish at (-0.5,
   * -0.0283203125). Interval Newton took f(xInit) rounded to nearest: at the midpoint of the wide
   * box of x0, f1 is about 5e9, and its rounding error moved x1 off its root by 1e-7.
   */
  @Test
  void equationSystemEnclosesTheValuesOfTheFunctionsAtTheMidpoint() {
    Store store = new Store();
    FloatVar x0 = new FloatVar(store, "x0", -28860.38038837829, 38162.48311171986);
    FloatVar x1 = new FloatVar(store, "x1", -6.554470410961514, 10.15232871438699);
    FloatVar f0 = new FloatVar(store, "f0", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {x0, f0}, new double[] {-11, -1}, "==", 5.5));
    FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
    store.impose(
        new LinearFloat(
            new FloatVar[] {x1, x0, f1},
            new double[] {-1, -1032192.5, -1},
            "==",
            516096.2783203125));

    store.impose(new EquationSystem(store, new FloatVar[] {f0, f1}, new FloatVar[] {x0, x1}));

    assertThat(store.consistency()).isTrue();
    assertThat(x0.min()).isLessThanOrEqualTo(-0.5);
    assertThat(x0.max()).isGreaterThanOrEqualTo(-0.5);
    assertThat(x1.min()).isLessThanOrEqualTo(-0.0283203125);
    assertThat(x1.max()).isGreaterThanOrEqualTo(-0.0283203125);
  }

  /**
   * x0 + c x1^2 = 1 + c and c x0^2 + x1 = 1 + c with c = 1023/2048 vanish at (1, 1). The Jacobian
   * is diagonally dominant by a ratio near 1, so Gauss-Seidel from zero had not converged after its
   * 100 iterations, and its last iterate, which missed the root, pruned the box.
   */
  @Test
  void equationSystemKeepsTheRootWhenGaussSeidelConvergesSlowly() {
    double c = 1023.0 / 2048;
    Store store = new Store();
    FloatVar x0 = new FloatVar(store, "x0", 0.999, 1.0005);
    FloatVar x1 = new FloatVar(store, "x1", 0.999, 1.0005);
    FloatVar square0 = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(x0, x0, square0));
    FloatVar square1 = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(x1, x1, square1));
    FloatVar f0 = new FloatVar(store, "f0", -1e150, 1e150);
    store.impose(
        new LinearFloat(new FloatVar[] {x0, square1, f0}, new double[] {1, c, -1}, "==", 1 + c));
    FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
    store.impose(
        new LinearFloat(new FloatVar[] {square0, x1, f1}, new double[] {c, 1, -1}, "==", 1 + c));

    store.impose(new EquationSystem(store, new FloatVar[] {f0, f1}, new FloatVar[] {x0, x1}));

    assertThat(store.consistency()).isTrue();
    assertThat(x0.min()).isLessThanOrEqualTo(1.0);
    assertThat(x0.max()).isGreaterThanOrEqualTo(1.0);
    assertThat(x1.min()).isLessThanOrEqualTo(1.0);
    assertThat(x1.max()).isGreaterThanOrEqualTo(1.0);
  }

  /**
   * x + 2^-60 x - y = 2^60 holds at x = 2^60 + 256, y = 257 + 2^-52. The row merged the two weights
   * of x into the double 1, which lost the 2^-60 x and cut y at 256.
   */
  @Test
  void linearFloatKeepsTheExactWeightOfARepeatedVariable() {
    double big = Math.scalb(1.0, 60);
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", big, big + 256);
    FloatVar y = new FloatVar(store, "y", 0, 300);
    store.impose(
        new LinearFloat(
            new FloatVar[] {x, x, y}, new double[] {1, Math.scalb(1.0, -60), -1}, "==", big));

    assertThat(store.consistency()).isTrue();
    assertThat(y.max()).isGreaterThanOrEqualTo(257.0);
  }

  /** The decomposition of cos printed its constraints before it had made them. */
  @Test
  void cosDecompositionPrintsBeforeItIsImposed() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 0, 1);
    FloatVar q = new FloatVar(store, "q", -1, 1);
    CosPeqRdecomposed cos = new CosPeqRdecomposed(p, q);
    assertThat(cos.toString()).startsWith("Decomposition of CosPeqR(");
    cos.imposeDecomposition(store);
    assertThat(store.consistency()).isTrue();
    assertThat(cos.toString()).contains("PplusCeqR").contains("SinPeqR");
    assertThat(q.min()).isLessThanOrEqualTo(Math.cos(1));
    assertThat(q.max()).isGreaterThanOrEqualTo(1.0);
  }

  /**
   * f0 = 1e160 x0 - 1e159 and f1 = x1 - 0.5 vanish at (0.1, 0.5). The derivative of f0 is 1e160,
   * and the variables of the derivatives were bounded by 1e150, so the equation system failed.
   */
  @Test
  void equationSystemKeepsTheRootOfAFunctionWhoseDerivativeExceeds1e150() {
    Store store = new Store();
    FloatVar x0 = new FloatVar(store, "x0", 0, 1);
    FloatVar x1 = new FloatVar(store, "x1", 0, 1);
    FloatVar f0 = new FloatVar(store, "f0", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {x0, f0}, new double[] {1e160, -1}, "==", 1e159));
    FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {x1, f1}, new double[] {1, -1}, "==", 0.5));

    store.impose(new EquationSystem(store, new FloatVar[] {f0, f1}, new FloatVar[] {x0, x1}));

    assertThat(store.consistency()).isTrue();
    assertThat(x0.min()).isLessThanOrEqualTo(0.1);
    assertThat(x0.max()).isGreaterThanOrEqualTo(0.1);
    assertThat(x1.min()).isLessThanOrEqualTo(0.5);
    assertThat(x1.max()).isGreaterThanOrEqualTo(0.5);
  }

  /**
   * Nonlinear primitives meeting a line at a tangent point (x * y = 1 with x + y = 2, exp(x) = x +
   * 1, ln(x) = x - 1, 1 / x = 2 - x, x * x = 2 x - 1 by PmulCeqR, sin, atan and tanh of x = x) or
   * at a root where the curve is flat (x0 * x1 * x1 = -0.5 with x0 + x1 = 0.5) shrink the width
   * only by a small ratio per pass, and Store.consistency() never returned: only the linear rows
   * and the strict orders stopped such steps. Every narrowing of a float domain now does.
   */
  @Test
  void nonlinearFloatPrimitivesReachAFixpointAtATangentRoot() {
    List<Function<Store, FloatVar[]>> models = new ArrayList<>();
    models.add(
        s -> {
          FloatVar x0 = new FloatVar(s, "x0", -0.5219032488834527, -0.4511718587745797);
          FloatVar x1 = new FloatVar(s, "x1", -0.6913413159003383, 2.581447438593339);
          FloatVar t1 = new FloatVar(s, "t1", -1e150, 1e150);
          FloatVar t = new FloatVar(s, "t", -1e150, 1e150);
          s.impose(new PmulQeqR(x0, x1, t1));
          s.impose(new PmulQeqR(t1, x1, t));
          s.impose(new PeqC(t, -0.5));
          s.impose(new PplusQeqR(x0, x1, new FloatVar(s, 0.5, 0.5)));
          return new FloatVar[] {x0, x1};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.7, 2.3);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new PmulQeqR(x, y, new FloatVar(s, 1, 1)));
          s.impose(new PplusQeqR(x, y, new FloatVar(s, 2, 2)));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.7, 2.3);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new ExpPeqR(x, y));
          s.impose(new PplusCeqR(x, 1, y));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.7, 2.3);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new LnPeqR(x, y));
          s.impose(new PplusCeqR(y, 1, x));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.7, 2.3);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new PdivQeqR(new FloatVar(s, 1, 1), x, y));
          s.impose(new PplusQeqR(x, y, new FloatVar(s, 2, 2)));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.7, 2.3);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          FloatVar sq = new FloatVar(s, "sq", -1e6, 1e6);
          s.impose(new PmulCeqR(x, 2, y));
          s.impose(new PmulQeqR(x, x, sq));
          s.impose(new PplusCeqR(sq, 1, y));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.6, 0.9);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new SinPeqR(x, y));
          s.impose(new PeqQ(x, y));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.6, 0.9);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new AtanPeqR(x, y));
          s.impose(new PeqQ(x, y));
          return new FloatVar[] {x, y};
        });
    models.add(
        s -> {
          FloatVar x = new FloatVar(s, "x", -0.6, 0.9);
          FloatVar y = new FloatVar(s, "y", -0.6, 2.9);
          s.impose(new HyperbolicPeqR(x, HyperbolicPeqR.Function.TANH, y));
          s.impose(new PeqQ(x, y));
          return new FloatVar[] {x, y};
        });
    double[][] roots = {{-0.5, 1}, {1, 1}, {0, 1}, {1, 0}, {1, 1}, {1, 2}, {0, 0}, {0, 0}, {0, 0}};
    for (int i = 0; i < models.size(); i++) {
      Function<Store, FloatVar[]> model = models.get(i);
      double[] root = roots[i];
      assertTimeoutPreemptively(
          Duration.ofSeconds(20),
          () -> {
            Store store = new Store();
            FloatVar[] vars = model.apply(store);
            assertThat(store.consistency()).isTrue();
            for (int j = 0; j < vars.length; j++) {
              assertThat(vars[j].min()).as(vars[j].toString()).isLessThanOrEqualTo(root[j]);
              assertThat(vars[j].max()).as(vars[j].toString()).isGreaterThanOrEqualTo(root[j]);
            }
          },
          "model " + i);
    }
  }

  /**
   * P / Q = R removes the float 0.0 from a bound of Q and repeats until it is gone. After a
   * thousand narrowings of Q in one Store.consistency() (a tangent root of x * y = 1 with x + y =
   * 2, Q = x - 1.001), the stall limit skipped that one-ulp step, so the loop never ended once P
   * {@literal <=} 0 had moved the upper bound of Q to 0.0. Q = -0.001 is a solution.
   */
  @Test
  void divisionRemovesZeroFromTheDivisorAfterManyNarrowings() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          Store store = new Store();
          FloatVar x = new FloatVar(store, "x", -10, 10);
          FloatVar y = new FloatVar(store, "y", -10, 10);
          FloatVar q = new FloatVar(store, "q", -1, 1);
          FloatVar p = new FloatVar(store, "p", -1, 1);
          FloatVar r = new FloatVar(store, "r", 1, 2);
          store.impose(new PdivQeqR(p, q, r));
          store.impose(new PmulQeqR(x, y, new FloatVar(store, 1, 1)));
          store.impose(new PplusQeqR(x, y, new FloatVar(store, 2, 2)));
          store.impose(new PplusCeqR(q, 1.001, x));
          store.impose(
              new LinearFloat(
                  new FloatVar[] {p, new FloatVar(store, 0, 0)}, new double[] {1, 1}, "<=", 0));
          assertThat(store.consistency()).isTrue();
          assertThat(q.max()).isLessThan(0.0);
          assertThat(q.min()).isLessThanOrEqualTo(-0.001);
        });
  }

  /**
   * Derivative posted d ln(q) as d(q) - 1/q, the derivative of sqrt(p) as d(p) / sqrt(p) (and that
   * of p = r^2 as 1 / sqrt(p)), and the slope n p^(n-1) of a power with 0 < n < 1 as a PowPeqR with
   * a negative exponent, which its constructor rejects.
   */
  @Test
  void derivativesOfLogarithmSquareRootAndFractionalPowerHoldTheirValue() {
    List<BiFunction<Store, FloatVar, FloatVar>> functions = new ArrayList<>();
    List<double[]> pointAndDerivative = new ArrayList<>();
    functions.add(
        (s, x) -> {
          FloatVar f = new FloatVar(s, -1e150, 1e150);
          s.impose(new LnPeqR(x, f));
          return f;
        });
    pointAndDerivative.add(new double[] {4, 0.25});
    functions.add(
        (s, x) -> {
          FloatVar f = new FloatVar(s, -1e150, 1e150);
          s.impose(new SqrtPeqR(x, f));
          return f;
        });
    pointAndDerivative.add(new double[] {4, 0.25});
    functions.add(
        (s, x) -> {
          FloatVar f = new FloatVar(s, -1e150, 1e150);
          s.impose(new SqrtPeqR(f, x));
          return f;
        });
    pointAndDerivative.add(new double[] {2, 4});
    functions.add(
        (s, x) -> {
          FloatVar f = new FloatVar(s, -1e150, 1e150);
          s.impose(new PowPeqR(x, 0.5, f));
          return f;
        });
    pointAndDerivative.add(new double[] {4, 0.25});
    for (int i = 0; i < functions.size(); i++) {
      double at = pointAndDerivative.get(i)[0];
      double expected = pointAndDerivative.get(i)[1];
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", at, Math.nextUp(at));
      FloatVar f = functions.get(i).apply(store, x);
      Derivative.init(store);
      FloatVar d = Derivative.getDerivative(store, f, Set.of(x), x);
      assertThat(store.consistency()).as("function " + i).isTrue();
      assertThat(d.min()).as("function " + i).isCloseTo(expected, offset(1e-9));
      assertThat(d.max()).as("function " + i).isCloseTo(expected, offset(1e-9));
    }
  }

  /**
   * With an index offset of 600,000,000 the positions lie beyond MAX_INT. The index pruning removed
   * the unsupported positions with in(complement), and the complement ends at MAX_INT, so both
   * elements removed every position and failed although positions 2 and 3 hold v in 2..3.
   */
  @Test
  void floatElementsKeepIndexValuesBeyondMaxInt() {
    int offset = 600_000_000;
    double[] values = {1.0, 2.0, 3.0};
    for (boolean variable : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar index = new IntVar(store, "index", offset + 1, offset + 3);
      FloatVar value = new FloatVar(store, "value", 2.0, 3.0);
      if (variable) {
        FloatVar[] list = new FloatVar[values.length];
        for (int i = 0; i < values.length; i++) {
          list[i] = new FloatVar(store, "f" + i, values[i], values[i]);
        }
        store.impose(new ElementFloatVariable(index, list, value, offset));
      } else {
        store.impose(new ElementFloat(index, values, value, offset));
      }

      assertThat(store.consistency()).as("variable list %s", variable).isTrue();
      assertThat(index.min()).isEqualTo(offset + 2);
      assertThat(index.max()).isEqualTo(offset + 3);
    }
  }

  /**
   * XeqP bounded x by MIN_INT..MAX_INT whenever a bound of p lay beyond that range, so x in
   * 600,000,000..600,000,005 = p in 600,000,001.5..600,000,003.5 failed, and x = p near MAX_INT
   * lost its values above MAX_INT.
   */
  @Test
  void xeqPKeepsIntegersBeyondMaxInt() {
    for (int far : new int[] {600_000_000, -600_000_005, IntDomain.MAX_INT - 2}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", far, far + 5);
      FloatVar p = new FloatVar(store, "p", far + 1.5, far + 3.5);
      store.impose(new XeqP(x, p));

      assertThat(store.consistency()).as("x from %d", far).isTrue();
      assertThat(x.min()).as("x from %d", far).isEqualTo(far + 2);
      assertThat(x.max()).as("x from %d", far).isEqualTo(far + 3);
    }
  }

  /**
   * A bound constraint such as PlteqC prunes once, when it is imposed, and is never woken again, so
   * a narrowing of it that the stall rule (after 1000 narrowings of the variable in one
   * propagation) or org.jacop.floats.minReduction skipped was lost for good: x = 999.7 was accepted
   * with x {@literal <=} 999.5, and y {@literal >=} 0 left y in -0.5..1000.
   */
  @Test
  void oneShotBoundIsNeverSkipped() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 1000);
    for (int i = 0; i < 1100; i++) {
      store.impose(new PlteqC(x, 1000 - i * 1e-4));
    }
    store.impose(new PlteqC(x, 999.5));
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isLessThanOrEqualTo(999.5);

    double ratio = FloatDomain.minReduction();
    FloatDomain.setMinReduction(0.01);
    try {
      Store other = new Store();
      FloatVar y = new FloatVar(other, "y", -0.5, 1000);
      other.impose(new PgteqC(y, 0.0));
      assertThat(other.consistency()).isTrue();
      assertThat(y.min()).isGreaterThanOrEqualTo(0.0);
    } finally {
      FloatDomain.setMinReduction(ratio);
    }
  }

  /**
   * x * x - f = 0.25 with x in -1..1 has the roots -0.5 and 0.5. An equation system of one equation
   * inverted its 1 by 1 Jacobian when the derivative 2x held 0, and the cofactor of a 1 by 1 matrix
   * took the determinant of an empty minor, which threw ArrayIndexOutOfBoundsException.
   */
  @Test
  void equationSystemOfOneEquationKeepsItsRoots() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -1, 1);
    FloatVar square = new FloatVar(store, -1e150, 1e150);
    store.impose(new PmulQeqR(x, x, square));
    FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
    store.impose(new LinearFloat(new FloatVar[] {square, f}, new double[] {1, -1}, "==", 0.25));

    store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(-0.5);
    assertThat(x.max()).isGreaterThanOrEqualTo(0.5);
  }

  @Test
  void equationSystemKeepsTheRootOfAFunctionWeightedOtherThanMinusOneOnAWideBox() {
    // the derivative of a linear function weighted w was built with the quotients weight / -w
    // rounded to nearest, a point beside the exact derivative, and the Newton step over a wide
    // box missed a root that is not a double
    double e = -2.5517634385841284;
    double root = e / 1.625;
    double[][] cases = {
      {-3, -50000, 100000}, {3, -50000, 100000}, {7, -100000, 26000}, {0.1, -9.5e7, 1e8}
    };
    for (double[] c : cases) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", c[1], c[2]);
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      store.impose(new LinearFloat(new FloatVar[] {x, f}, new double[] {1.625, c[0]}, "==", e));
      store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

      assertThat(store.consistency()).as("weight " + c[0]).isTrue();
      assertThat(x.min()).as("weight " + c[0]).isLessThanOrEqualTo(root);
      assertThat(x.max()).as("weight " + c[0]).isGreaterThanOrEqualTo(root);
    }
  }

  @Test
  void equationSystemEnclosesCosNearMinusHalfPi() throws ReflectiveOperationException {
    // cos was evaluated as sin(p + Math.PI / 2) with the sum rounded outwards by an ulp, but
    // Math.PI / 2 lies 6.1e-17 below pi/2 and near -pi/2 the ulp of the sum is smaller than that
    Method cosBounds =
        Class.forName("org.jacop.floats.constraints.MultivariateIntervalNewton")
            .getDeclaredMethod("cosBounds", double.class, double.class);
    cosBounds.setAccessible(true);
    Random random = new Random(7);
    for (int i = 0; i < 2000; i++) {
      double p =
          i == 0
              ? -Math.PI / 2
              : i % 2 == 0
                  ? -Math.PI / 2 + (random.nextDouble() - 0.5) * Math.pow(10, -random.nextInt(16))
                  : (random.nextDouble() - 0.5) * 20;
      // Math.cos is within an ulp of cos
      double cos = Math.cos(p);
      FloatIntervalDomain d = (FloatIntervalDomain) cosBounds.invoke(null, p, p);
      assertThat(d.max()).as("cos(" + p + ")").isGreaterThanOrEqualTo(Math.nextDown(cos));
      assertThat(d.min()).as("cos(" + p + ")").isLessThanOrEqualTo(Math.nextUp(cos));
    }
  }

  @Test
  void equationSystemTakesTheSinCosOrExpOfAResultUsedWithWeightMinusOneInAnotherRow() {
    // g = h(x) used as x - g - f2 = c (weight -1 of g) was resolved to that row instead of to
    // h, and the system was rejected: "0 constraints define a function for variable f2"
    for (int k = 0; k < 3; k++) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0, 2);
      FloatVar y = new FloatVar(store, "y", -10, 10);
      FloatVar g = new FloatVar(store, "g", -1e150, 1e150);
      FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
      FloatVar f2 = new FloatVar(store, "f2", -1e150, 1e150);
      DoubleUnaryOperator h;
      DoubleUnaryOperator dh;
      double c;
      switch (k) {
        case 0 -> {
          store.impose(new SinPeqR(x, g));
          h = Math::sin;
          dh = Math::cos;
          c = 0.1;
        }
        case 1 -> {
          store.impose(new CosPeqR(x, g));
          h = Math::cos;
          dh = v -> -Math.sin(v);
          c = 0.5;
        }
        default -> {
          store.impose(new ExpPeqR(x, g));
          h = Math::exp;
          dh = Math::exp;
          c = -2;
        }
      }
      // f1 = y - h(x), f2 = x - h(x) - c
      store.impose(new LinearFloat(new FloatVar[] {y, g, f1}, new double[] {1, -1, -1}, "==", 0));
      store.impose(new LinearFloat(new FloatVar[] {x, g, f2}, new double[] {1, -1, -1}, "==", c));
      double root = 1;
      for (int i = 0; i < 100; i++) {
        root -= (root - h.applyAsDouble(root) - c) / (1 - dh.applyAsDouble(root));
      }

      store.impose(new EquationSystem(store, new FloatVar[] {f1, f2}, new FloatVar[] {x, y}));

      assertThat(store.consistency()).as("case " + k).isTrue();
      assertThat(x.min()).as("case " + k).isLessThanOrEqualTo(root + 1e-9);
      assertThat(x.max()).as("case " + k).isGreaterThanOrEqualTo(root - 1e-9);
      assertThat(y.min()).as("case " + k).isLessThanOrEqualTo(h.applyAsDouble(root) + 1e-9);
      assertThat(y.max()).as("case " + k).isGreaterThanOrEqualTo(h.applyAsDouble(root) - 1e-9);
    }
  }

  @Test
  void equationSystemComputesSinCosExpAndAnyWeightOfItsFunction() {
    // the middle values of sin, cos and exp and a function weighted other than -1 in its
    // defining row threw a RuntimeException at the first consistency
    double[] weights = {-1, 2, 0.1};
    for (int k = 0; k < 4; k++) {
      for (double weight : weights) {
        Store store = new Store();
        FloatVar x = new FloatVar(store, "x", 0, 1);
        FloatVar g = new FloatVar(store, "g", -1e150, 1e150);
        double root;
        switch (k) {
          case 0 -> {
            store.impose(new SinPeqR(x, g));
            root = Math.asin(0.25);
          }
          case 1 -> {
            store.impose(new CosPeqR(x, g));
            root = Math.acos(0.75);
          }
          case 2 -> {
            store.impose(new ExpPeqR(x, g));
            root = Math.log(1.25);
          }
          default -> {
            store.impose(new PmulQeqR(x, x, g));
            root = 0.5;
          }
        }
        double c = k == 1 ? 0.75 : k == 2 ? 1.25 : 0.25;
        FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
        store.impose(new LinearFloat(new FloatVar[] {g, f}, new double[] {1, weight}, "==", c));

        store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

        assertThat(store.consistency()).as("case " + k + ", weight " + weight).isTrue();
        assertThat(x.min()).as("case " + k + ", weight " + weight).isLessThanOrEqualTo(root);
        assertThat(x.max()).as("case " + k + ", weight " + weight).isGreaterThanOrEqualTo(root);
      }
    }
  }

  @Test
  void equationSystemRejectsAFunctionItCannotEvaluateWhenBuilt() {
    // a square root or a power has a derivative but no middle value: a RuntimeException at the
    // first consistency; an absolute value has no derivative: UnsupportedOperationException
    for (int k = 0; k < 3; k++) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 0, 1);
      FloatVar g = new FloatVar(store, "g", -1e150, 1e150);
      switch (k) {
        case 0 -> store.impose(new SqrtPeqR(x, g));
        case 1 -> store.impose(new PowPeqR(x, 3, g));
        default -> store.impose(new AbsPeqR(x, g));
      }
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      store.impose(new LinearFloat(new FloatVar[] {g, f}, new double[] {1, -1}, "==", 0.25));
      assertThatThrownBy(() -> new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}))
          .as("case " + k)
          .isInstanceOf(IllegalArgumentException.class);
    }
  }

  @Test
  void equationSystemEvaluatesTheNumeratorAndTheQuotientOfADivision() {
    // PdivQeqR(p, q, r) keeps the quotient r in its field p and the numerator p in its field r;
    // the middle value of the numerator was computed as quotient / divisor, a wrong failure, and
    // the quotient had no middle value, so the system was rejected
    for (double[] box : new double[][] {{1, 4}, {1.5, 2.2}, {1.9, 2.6}, {0.5, 8}}) {
      // u / x = 3, f = u - 6 = 3x - 6, root x = 2
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", box[0], box[1]);
      FloatVar three = new FloatVar(store, "three", 3, 3);
      FloatVar u = new FloatVar(store, "u", -1e150, 1e150);
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      store.impose(new PdivQeqR(u, x, three));
      store.impose(new LinearFloat(new FloatVar[] {u, f}, new double[] {1, -1}, "==", 6));
      store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

      assertThat(store.consistency()).as("numerator, x in " + box[0] + ".." + box[1]).isTrue();
      assertThat(x.min()).isLessThanOrEqualTo(2.0);
      assertThat(x.max()).isGreaterThanOrEqualTo(2.0);
    }
    // the middle of [-1, 1] divides by 0: no Newton step there
    for (double[] box : new double[][] {{0.25, 1}, {-1, 1}, {0.1, 3}, {1, 3}}) {
      // g = 1 / x, f = g - 2, root x = 0.5
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", box[0], box[1]);
      FloatVar one = new FloatVar(store, "one", 1, 1);
      FloatVar g = new FloatVar(store, "g", -1e150, 1e150);
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      store.impose(new PdivQeqR(one, x, g));
      store.impose(new LinearFloat(new FloatVar[] {g, f}, new double[] {1, -1}, "==", 2));
      boolean consistent;
      try {
        store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
        consistent = store.consistency();
      } catch (FailException e) {
        consistent = false;
      }

      boolean root = box[0] <= 0.5 && 0.5 <= box[1];
      assertThat(consistent).as("quotient, x in " + box[0] + ".." + box[1]).isEqualTo(root);
      if (root) {
        assertThat(x.min()).isLessThanOrEqualTo(0.5);
        assertThat(x.max()).isGreaterThanOrEqualTo(0.5);
      }
    }
  }

  /**
   * FloatIntervalDomain.emptyDomain, returned by subtract, intersect and recentDomainPruning, is
   * shared by the whole JVM: unionAdapt on such a result, or a float variable created with
   * FloatIntervalDomain.EMPTY and given values by addDom, changed it for every later caller.
   */
  @Test
  void sharedEmptyFloatDomainStaysEmpty() {
    FloatDomain empty = new FloatIntervalDomain(1, 3).intersect(new FloatIntervalDomain());
    try {
      assertThat(empty.isEmpty()).isTrue();
      assertThatThrownBy(() -> empty.unionAdapt(7, 8))
          .isInstanceOf(UnsupportedOperationException.class);
      assertThatThrownBy(() -> empty.addDom(new FloatIntervalDomain(7, 8)))
          .isInstanceOf(UnsupportedOperationException.class);

      Store store = new Store();
      FloatVar v = new FloatVar(store, "v", FloatIntervalDomain.EMPTY);
      v.addDom(1, 3);
      assertThat(v.min()).isEqualTo(1.0);
      assertThat(v.max()).isEqualTo(3.0);

      assertThat(FloatIntervalDomain.EMPTY.isEmpty()).isTrue();
      assertThat(new FloatIntervalDomain(1, 3).intersect(new FloatIntervalDomain()).isEmpty())
          .isTrue();
    } finally {
      // without the protection, leave the shared domain empty for the other tests
      FloatIntervalDomain.emptyDomain.clear();
    }
  }

  // the equation system of x * x / x - 2 = 0 and z - 3 = 0, whose first function is a quotient
  private static EquationSystem quotientSystem(Store store, FloatVar x) {
    FloatVar sq = new FloatVar(store, "sq", -1e150, 1e150);
    store.impose(new PmulQeqR(x, x, sq));
    FloatVar q = new FloatVar(store, "q", -1e150, 1e150);
    store.impose(new PdivQeqR(sq, x, q));
    FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
    store.impose(new PplusCeqR(q, -2, f));
    FloatVar z = new FloatVar(store, "z", 0, 5);
    FloatVar g = new FloatVar(store, "g", -1e150, 1e150);
    store.impose(new PplusCeqR(z, -3, g));
    return new EquationSystem(store, new FloatVar[] {f, g}, new FloatVar[] {x, z});
  }

  /**
   * Derivative.init empties the derivative constraints of its store, so that a derivative variable
   * is defined by the constraints of its derivative and can itself be differentiated: d(3u^2)/du =
   * 6u. With the derivative constraints of every init kept, the second derivative was ambiguous.
   */
  @Test
  void derivativeVariableIsDifferentiatedAgainAfterInit() {
    Store store = new Store();
    FloatVar u = new FloatVar(store, "u", 1, 2);
    FloatVar uu = new FloatVar(store, "uu", -1e150, 1e150);
    store.impose(new PmulQeqR(u, u, uu));
    FloatVar uuu = new FloatVar(store, "uuu", -1e150, 1e150);
    store.impose(new PmulQeqR(uu, u, uuu));
    Derivative.init(store);
    FloatVar d1 = Derivative.getDerivative(store, uuu, Set.of(u), u);
    Derivative.init(store);
    FloatVar d2 = Derivative.getDerivative(store, d1, Set.of(u), u);
    assertThat(store.consistency()).isTrue();
    assertThat(d1.min()).isCloseTo(3.0, offset(1e-9));
    assertThat(d1.max()).isCloseTo(12.0, offset(1e-9));
    assertThat(d2.min()).isCloseTo(6.0, offset(1e-9));
    assertThat(d2.max()).isCloseTo(12.0, offset(1e-9));

    // the init of a second system on the same functions makes the derivative constraints of the
    // first define only its derivative variables, not the variables of the model they read
    Store one = new Store();
    FloatVar x = new FloatVar(one, "x", 1.5, 3);
    FloatVar sq = new FloatVar(one, "sq", -1e150, 1e150);
    one.impose(new PmulQeqR(x, x, sq));
    FloatVar q = new FloatVar(one, "q", -1e150, 1e150);
    one.impose(new PdivQeqR(sq, x, q));
    FloatVar f = new FloatVar(one, "f", -1e150, 1e150);
    one.impose(new PplusCeqR(q, -2, f));
    FloatVar z = new FloatVar(one, "z", 0, 5);
    FloatVar g = new FloatVar(one, "g", -1e150, 1e150);
    one.impose(new PplusCeqR(z, -3, g));
    FloatVar h = new FloatVar(one, "h", -1e150, 1e150);
    one.impose(new PmulQeqR(sq, z, h));
    FloatVar[] functions = {f, g};
    FloatVar[] variables = {x, z};
    EquationSystem first = new EquationSystem(one, functions, variables);
    EquationSystem second = new EquationSystem(one, functions, variables);
    one.impose(first);
    one.impose(second);
    assertThat(one.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(2.0);
    assertThat(x.max()).isGreaterThanOrEqualTo(2.0);
  }

  /**
   * A constraint given by Derivative.defineConstraint defines its variable until the next init of
   * its store, also when nothing else holds it; it was held weakly and lost at a garbage
   * collection, and an init did not forget it.
   */
  @Test
  void definitionOfAVariableLastsUntilTheNextInitOfItsStore() {
    Store store = new Store();
    FloatVar p = new FloatVar(store, "p", 2, 4);
    FloatVar r = new FloatVar(store, "r", -1e150, 1e150);
    store.impose(new PmulQeqR(p, p, r));
    // p * p = 3 * p, so p = 3
    store.impose(new PmulCeqR(p, 3, r));
    Derivative.init(store);
    // not imposed: only the definition holds it
    Derivative.defineConstraint(r, new PmulCeqR(p, 5, r));
    // an init of another store keeps the definition
    Derivative.init(new Store());
    WeakReference<Object> canary = new WeakReference<>(new Object());
    for (int i = 0; i < 20 && canary.get() != null; i++) {
      System.gc();
    }
    FloatVar d = Derivative.getDerivative(store, r, Set.of(p), p);
    assertThat(store.consistency()).isTrue();
    assertThat(d.min()).isEqualTo(5.0);
    assertThat(d.max()).isEqualTo(5.0);

    Derivative.init(store);
    assertThatThrownBy(() -> Derivative.getDerivative(store, r, Set.of(p), p))
        .isInstanceOf(IllegalArgumentException.class)
        .hasMessageContaining("ambiguous");
  }

  /**
   * Derivative kept the store of its last init and the derivative constraints posted since then in
   * statics. An equation system built in a second store made the first one take its own derivative
   * constraints for model constraints, so the quotient of quotientSystem had two definitions and
   * the Newton method threw; getDerivative posted to the store of the last init, not to its own.
   */
  @Test
  void derivativesOfTwoStoresStayInTheirStores() {
    Store first = new Store();
    FloatVar x = new FloatVar(first, "x", 1.5, 3);
    EquationSystem system = quotientSystem(first, x);
    Store second = new Store();
    FloatVar y = new FloatVar(second, "y", 1.5, 3);
    second.impose(quotientSystem(second, y));
    assertThat(second.consistency()).isTrue();
    first.impose(system);
    assertThat(first.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(2.0);
    assertThat(x.max()).isGreaterThanOrEqualTo(2.0);

    Store one = new Store();
    FloatVar u = new FloatVar(one, "u", 1, 2);
    FloatVar uu = new FloatVar(one, "uu", -1e150, 1e150);
    one.impose(new PmulQeqR(u, u, uu));
    Store other = new Store();
    Derivative.init(one);
    Derivative.init(other);
    int constraints = other.numberConstraints();
    FloatVar d = Derivative.getDerivative(one, uu, Set.of(u), u);
    assertThat(other.numberConstraints()).isEqualTo(constraints);
    assertThat(one.consistency()).isTrue();
    // d = 2u in 2..4
    assertThat(d.min()).isCloseTo(2.0, offset(1e-9));
    assertThat(d.max()).isCloseTo(4.0, offset(1e-9));
  }

  /**
   * PminusQeqR(f, sq, m) is f - sq = m, so it defines its minuend f = m + sq: the Newton method
   * computed f as m - sq, and the system lost the root sqrt(2) of f = x * x - 2 on 1..2.
   */
  @Test
  void equationSystemValuesTheMinuendOfADifferenceAsASum() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 1, 2);
    FloatVar sq = new FloatVar(store, "sq", -1e150, 1e150);
    store.impose(new PmulQeqR(x, x, sq));
    FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
    FloatVar m = new FloatVar(store, "m", -2, -2);
    store.impose(new PminusQeqR(f, sq, m));
    store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(Math.sqrt(2));
    assertThat(x.max()).isGreaterThanOrEqualTo(Math.sqrt(2));
  }

  /**
   * PminusQeqR(sq, two, f) and PminusCeqR(sq, 2, f) define their difference f = sq - 2 for an
   * equation system: Derivative did not take them for a definition of f, and the system threw
   * IllegalArgumentException ("does not define a function").
   */
  @Test
  void equationSystemTakesADifferenceForTheDefinitionOfItsResult() {
    for (int k = 0; k < 2; k++) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", 1, 2);
      FloatVar sq = new FloatVar(store, "sq", -1e150, 1e150);
      store.impose(new PmulQeqR(x, x, sq));
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      if (k == 0) {
        store.impose(new PminusQeqR(sq, new FloatVar(store, "two", 2, 2), f));
      } else {
        store.impose(new PminusCeqR(sq, 2, f));
      }
      store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
      assertThat(store.consistency()).isTrue();
      assertThat(x.min()).isLessThanOrEqualTo(Math.sqrt(2));
      assertThat(x.max()).isGreaterThanOrEqualTo(Math.sqrt(2));
      assertThat(x.max() - x.min()).isLessThan(1e-6);
    }
  }

  /**
   * An equation system takes a PminusQeqR for the definition of its difference only when no other
   * constraint defines it, and for the definition of its minuend otherwise: with sq = x * x (or sin
   * x) and f1 - y = sq, sq was defined twice ("2 constraints define a function") or f1 not at all;
   * the subtrahend and an addend had no value in the Newton method.
   */
  @Test
  void equationSystemTakesADifferenceForADefinitionOnlyWhenNothingElseDefinesIt() {
    for (int k = 0; k < 5; k++) {
      Store store = new Store();
      FloatVar x =
          new FloatVar(store, "x", k == 1 ? -0.5 : k > 1 ? 1 : -1.5, k == 1 ? 1 : k > 1 ? 2 : -0.5);
      FloatVar y = new FloatVar(store, "y", k == 1 ? -1 : -2, k == 1 ? 0.5 : 0);
      FloatVar t = new FloatVar(store, "t", -1e150, 1e150);
      FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
      FloatVar f2 = new FloatVar(store, "f2", -1e150, 1e150);
      FloatVar[] fs = {f1, f2};
      FloatVar[] xs = {x, y};
      double root = k == 1 ? 0 : k > 1 ? Math.sqrt(2) : -1;
      if (k == 1) {
        store.impose(new SinPeqR(x, t));
      } else {
        store.impose(new PmulQeqR(x, x, t));
      }
      if (k < 2) {
        // f1 - y = t, f2 = t + x: x * x + y = 0 and x * x + x = 0 (sin x + y, sin x + x)
        store.impose(new PminusQeqR(f1, y, t));
        store.impose(new PplusQeqR(t, x, f2));
      } else {
        // f1 = x * x - 2 as the subtrahend of t - f1 = 2, the addend of f1 + 2 = t, the minuend
        // of f1 - 2 = d with d = t - 4 defined twice
        FloatVar two = new FloatVar(store, "two", 2, 2);
        if (k == 2) {
          store.impose(new PminusQeqR(t, f1, two));
        } else if (k == 3) {
          store.impose(new PplusQeqR(f1, two, t));
        } else {
          FloatVar d = new FloatVar(store, "d", -1e150, 1e150);
          store.impose(new PplusCeqR(t, -4, d));
          store.impose(new PminusCeqR(f1, 2, d));
        }
        fs = new FloatVar[] {f1};
        xs = new FloatVar[] {x};
      }
      store.impose(new EquationSystem(store, fs, xs));
      assertThat(store.consistency()).as("case " + k).isTrue();
      assertThat(x.min()).as("case " + k).isLessThanOrEqualTo(root);
      assertThat(x.max()).as("case " + k).isGreaterThanOrEqualTo(root);
      assertThat(y.min()).as("case " + k).isLessThanOrEqualTo(k == 1 ? 0 : -1);
      assertThat(y.max()).as("case " + k).isGreaterThanOrEqualTo(k == 1 ? 0 : -1);
    }
  }

  /**
   * A subtraction defines its minuend when its difference has a fallback definition that is needed
   * for nothing else (an addend or a subtrahend over variables of the system or defined otherwise):
   * t + x = y, f0 = t - 1, f1 - y = t was rejected with "0 constraints define a function for
   * variable f1", as was t defined by sin(x) - t = y.
   */
  @Test
  void equationSystemTakesTheMinuendOfASubtractionWhoseDifferenceHasAFreeFallbackDefinition() {
    for (int k = 0; k < 2; k++) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", k == 0 ? -3 : -1, k == 0 ? 0 : 0.5);
      FloatVar y = new FloatVar(store, "y", k == 0 ? -2 : -0.5, 1);
      FloatVar t = new FloatVar(store, "t", -1e150, 1e150);
      FloatVar f0 = new FloatVar(store, "f0", -1e150, 1e150);
      FloatVar f1 = new FloatVar(store, "f1", -1e150, 1e150);
      if (k == 0) {
        // t = y - x, f0 = y - x - 1, f1 = 2y - x: root x = -2, y = -1
        store.impose(new PplusQeqR(t, x, y));
        store.impose(new PminusCeqR(t, 1, f0));
        store.impose(new PminusQeqR(f1, y, t));
      } else {
        // t = sin(x) - y, f0 = t, f1 = t + x: root x = 0, y = 0
        FloatVar s = new FloatVar(store, "s", -1e150, 1e150);
        store.impose(new SinPeqR(x, s));
        store.impose(new PminusQeqR(s, t, y));
        store.impose(new PminusCeqR(t, 0, f0));
        store.impose(new PminusQeqR(f1, x, t));
      }
      store.impose(new EquationSystem(store, new FloatVar[] {f0, f1}, new FloatVar[] {x, y}));
      assertThat(store.consistency()).as("case " + k).isTrue();
      double rx = k == 0 ? -2 : 0;
      double ry = k == 0 ? -1 : 0;
      assertThat(x.min()).as("case " + k).isLessThanOrEqualTo(rx);
      assertThat(x.max()).as("case " + k).isGreaterThanOrEqualTo(rx);
      assertThat(y.min()).as("case " + k).isLessThanOrEqualTo(ry);
      assertThat(y.max()).as("case " + k).isGreaterThanOrEqualTo(ry);
    }
  }

  /**
   * f = t1 - 7x with sqrt(t1) = t0 and t0 = sin(x), x in -0.05..1, has the root x = 0. The root t0
   * of the square root is narrowed to 0..0.03 while sin(x) reaches -0.05 over the box: at the
   * middle -0.01 the functions were evaluated with t0 = -0.01 outside its domain, the derivative 2
   * * t0 * cos(x) - 7 computed over the domain of t0 did not enclose the one there, and the Newton
   * step cut the root (FailException at impose).
   */
  @Test
  void equationSystemKeepsTheRootWhereAFunctionLeavesTheDomainOfAVariableItIsMadeOf() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -0.05, 1);
    FloatVar t0 = new FloatVar(store, -1e150, 1e150);
    FloatVar t1 = new FloatVar(store, -1e150, 1e150);
    FloatVar h = new FloatVar(store, -1e150, 1e150);
    FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
    store.impose(new SinPeqR(x, t0));
    store.impose(new SqrtPeqR(t1, t0));
    store.impose(new PmulCeqR(x, -7, h));
    store.impose(new PplusQeqR(t1, h, f));

    store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isLessThanOrEqualTo(0.0);
    assertThat(x.max()).isGreaterThanOrEqualTo(0.0);
  }

  /**
   * The derivatives of an equation system were posted to the store of the model, where 1 / (2 *
   * sqrt(x)), x^-0.5 and 1 / sqrt(1 - s * s) removed 0 from sqrt(x) and x and 1 from s, model
   * variables, and they stayed there when the system was rejected: s = sqrt(x) = 0, x^0.5 = 0 and s
   * = 1 were lost.
   */
  @Test
  void equationSystemDerivativesNeitherPruneTheModelNorStayAfterARejection() {
    for (int k = 0; k < 3; k++) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", k == 2 ? -1 : 0, k == 2 ? 1 : 4);
      FloatVar s = new FloatVar(store, "s", -1e150, 1e150);
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      switch (k) {
        case 0 -> store.impose(new SqrtPeqR(x, s));
        case 1 -> store.impose(new PowPeqR(x, 0.5, s));
        default -> store.impose(new SinPeqR(s, x));
      }
      store.impose(
          new LinearFloat(new FloatVar[] {s, f}, new double[] {1, -1}, "==", k == 2 ? 1.5 : 0));
      int variables = store.size();
      int constraints = store.numberConstraints();
      try {
        store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
      } catch (IllegalArgumentException e) {
        assertThat(store.size()).as("case " + k).isEqualTo(variables);
        assertThat(store.numberConstraints()).as("case " + k).isEqualTo(constraints);
      }
      store.impose(new PeqC(x, k == 2 ? 1 : 0));

      assertThat(store.consistency()).as("case " + k).isTrue();
    }
  }

  /** The check of the functions over the box printed each variable they leave on System.out. */
  @Test
  void equationSystemPrintsNothingWhenAFunctionLeavesTheDomainOfAVariable() {
    PrintStream out = System.out;
    ByteArrayOutputStream printed = new ByteArrayOutputStream();
    System.setOut(new PrintStream(printed, true, StandardCharsets.UTF_8));
    try {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", -0.05, 1);
      FloatVar t0 = new FloatVar(store, -1e150, 1e150);
      FloatVar t1 = new FloatVar(store, -1e150, 1e150);
      FloatVar h = new FloatVar(store, -1e150, 1e150);
      FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
      store.impose(new SinPeqR(x, t0));
      store.impose(new SqrtPeqR(t1, t0));
      store.impose(new PmulCeqR(x, -7, h));
      store.impose(new PplusQeqR(t1, h, f));
      store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));

      assertThat(store.consistency()).isTrue();
    } finally {
      System.setOut(out);
    }
    assertThat(printed.toString(StandardCharsets.UTF_8)).isEmpty();
  }

  /**
   * f = 3.5 (x + 0.25) x - 1.3125 vanishes at x = 0.5 and x = -0.75. At the stationary point x =
   * -0.125 the derivative is 0, so interval Newton does not narrow the box, and the system accepted
   * x = -0.125 with f = -1.3671875 as a solution.
   */
  @Test
  void equationSystemRejectsANonRootWhereTheJacobianIsSingular() {
    double precision = FloatDomain.precision();
    FloatDomain.setPrecision(1e-10);
    try {
      for (int k = 0; k < 2; k++) {
        Store store = new Store();
        FloatVar x =
            k == 0
                ? new FloatVar(store, "x", -0.125, -0.125)
                : new FloatVar(store, "x", -0.625, 1.25);
        FloatVar t = new FloatVar(store, "t", -1e150, 1e150);
        store.impose(new PplusCeqR(x, 0.25, t));
        FloatVar u = new FloatVar(store, "u", -1e150, 1e150);
        store.impose(new PmulQeqR(t, x, u));
        FloatVar f = new FloatVar(store, "f", -1e150, 1e150);
        store.impose(new LinearFloat(new FloatVar[] {u, f}, new double[] {3.5, -1}, "==", 1.3125));
        if (k == 0) {
          boolean consistent;
          try {
            store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
            consistent = store.consistency();
          } catch (FailException e) {
            consistent = false;
          }
          assertThat(consistent).isFalse();
          continue;
        }
        store.impose(new EquationSystem(store, new FloatVar[] {f}, new FloatVar[] {x}));
        DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        List<Double> found = new ArrayList<>();
        search.setSolutionListener(
            new SimpleSolutionListener<FloatVar>() {
              @Override
              public boolean executeAfterSolution(
                  Search<FloatVar> s, SelectChoicePoint<FloatVar> select) {
                found.add(x.min());
                return super.executeAfterSolution(s, select);
              }
            });
        search.getSolutionListener().searchAll(true);
        assertThat(search.labeling(store, new SplitSelectFloat<>(store, new FloatVar[] {x}, null)))
            .isTrue();
        assertThat(found)
            .isNotEmpty()
            .allSatisfy(v -> assertThat(Math.abs(v - 0.5)).isLessThan(1e-6));
      }
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * A split of [a, b] at mid gave the branches [a, mid] and [next(mid), b]: a real root strictly
   * between mid and next(mid) was in neither, and sin x = 0 on [7031138, 7031140] (root 2238109 pi
   * = 7031138.8277...) had no solution, from either side first.
   */
  @Test
  void splitKeepsARealRootBetweenTheMiddleAndTheNextDouble() {
    double precision = FloatDomain.precision();
    try {
      FloatDomain.setPrecision(1e-11);
      for (boolean leftFirst : new boolean[] {true, false}) {
        Store store = new Store();
        FloatVar x = new FloatVar(store, "x", 7031138.0, 7031140.0);
        FloatVar y = new FloatVar(store, "y", -1, 1);
        store.impose(new SinPeqR(x, y));
        store.impose(new PeqC(y, 0));
        DepthFirstSearch<FloatVar> search = new DepthFirstSearch<>();
        SplitSelectFloat<FloatVar> select = new SplitSelectFloat<>(store, new FloatVar[] {x}, null);
        select.leftFirst = leftFirst;
        search.setPrintInfo(false);
        assertThat(search.labeling(store, select)).as("leftFirst " + leftFirst).isTrue();
        assertThat(x.min()).isCloseTo(7031138.827738898, offset(1e-8));
      }
    } finally {
      FloatDomain.setPrecision(precision);
    }
  }

  /**
   * Max pruned the only variable that can be the maximum to the maximum's domain only when its min
   * was above the max of the others, never by the maximum's own min: max(-1, x) = m with m >= 10
   * left x unbounded, and FlatZinc float_max over an int2float searched x down from the int range
   * until it ran out of memory. Min had the same gap.
   */
  @Test
  void maxAndMinPruneTheOnlyVariableThatCanReachTheirBound() {
    for (boolean constantFirst : new boolean[] {true, false}) {
      Store store = new Store();
      FloatVar c = new FloatVar(store, "c", -1, -1);
      FloatVar x = new FloatVar(store, "x", -1e150, 1e150);
      FloatVar m = new FloatVar(store, "m", 10, 1e150);
      FloatVar[] list = constantFirst ? new FloatVar[] {c, x} : new FloatVar[] {x, c};
      store.impose(new Max(list, m));
      assertThat(store.consistency()).isTrue();
      assertThat(x.min()).as("max, constant first " + constantFirst).isEqualTo(10.0);

      store = new Store();
      c = new FloatVar(store, "c", 1, 1);
      x = new FloatVar(store, "x", -1e150, 1e150);
      m = new FloatVar(store, "m", -1e150, -10);
      list = constantFirst ? new FloatVar[] {c, x} : new FloatVar[] {x, c};
      store.impose(new Min(list, m));
      assertThat(store.consistency()).isTrue();
      assertThat(x.max()).as("min, constant first " + constantFirst).isEqualTo(-10.0);
    }
    // two variables can still be the maximum: neither is pruned below
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -100, 100);
    FloatVar y = new FloatVar(store, "y", -100, 100);
    FloatVar m = new FloatVar(store, "m", 10, 100);
    store.impose(new Max(new FloatVar[] {x, y}, m));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-100.0);
    assertThat(y.min()).isEqualTo(-100.0);
  }

  /**
   * ln and the inverse of exp stepped the bound of the argument one ulp outward before the
   * logarithm, which costs about 1.1e-16 absolute in the logarithm however small it is: ln of 1..2
   * had the lower bound -1.1e-16, and 1e16 ln x was then claimed to reach -0.55. The logarithm of
   * the bound itself, stepped outward, is within two ulps of the result.
   */
  @Test
  void lnBoundsAreWithinAnUlpOfTheLogarithmOfTheArgument() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 1, 2);
    FloatVar t = new FloatVar(store, "t", -1e100, 1e100);
    store.impose(new LnPeqR(x, t));
    assertThat(store.consistency()).isTrue();
    assertThat(t.min()).isLessThanOrEqualTo(0.0).isGreaterThan(-1e-300);

    store = new Store();
    FloatVar p = new FloatVar(store, "p", -1e100, 1e100);
    FloatVar q = new FloatVar(store, "q", 0.5, 1);
    store.impose(new ExpPeqR(p, q));
    assertThat(store.consistency()).isTrue();
    assertThat(p.max()).isGreaterThanOrEqualTo(0.0).isLessThan(1e-300);

    double[] points = {
      Double.MIN_VALUE,
      Double.MIN_NORMAL,
      1e-300,
      0.5,
      Math.nextDown(1.0),
      Math.nextUp(1.0),
      1 + 0x1p-10,
      Math.E,
      1e150,
      Double.MAX_VALUE
    };
    for (double a : points) {
      store = new Store();
      x = new FloatVar(store, "x", a, a);
      t = new FloatVar(store, "t", -1e100, 1e100);
      store.impose(new LnPeqR(x, t));
      assertThat(store.consistency()).as("ln %s", a).isTrue();
      double ln = Math.log(a);
      assertThat(t.min()).as("ln %s", a).isLessThan(ln).isGreaterThanOrEqualTo(Math.nextDown(ln));
      assertThat(t.max()).as("ln %s", a).isGreaterThan(ln).isLessThanOrEqualTo(Math.nextUp(ln));
    }
  }

  /**
   * Moving a divisor bound 0 to 4.9e-324 cuts the reals in (0, 4.9e-324) that an underflowed result
   * stands for: exp(p1) / exp(p2) = r with p1 = -800, p2 = -799 and r = 1 / e failed. Each cut is
   * reported to the listener, and divisorMayHoldUnderflow tells whether the divisor is such a
   * result (an exp below -744.4, a product of small factors away from 0), also when the exp is
   * imposed after the division, and not for a divisor that is no result (x in y = x * x, z = y /
   * x).
   */
  @Test
  void divisionReportsACutOfAnUnderflowedDivisor() {
    List<PdivQeqR> cuts = new ArrayList<>();
    Store store = new Store();
    FloatVar p1 = new FloatVar(store, "p1", -801, -799);
    FloatVar p2 = new FloatVar(store, "p2", -799.5, -798.5);
    FloatVar q1 = new FloatVar(store, "q1", 0, 1);
    FloatVar q2 = new FloatVar(store, "q2", 0, 1);
    FloatVar r = new FloatVar(store, "r", 0, 1000);
    store.impose(new ExpPeqR(p1, q1));
    store.impose(new ExpPeqR(p2, q2));
    PdivQeqR division = new PdivQeqR(q1, q2, r);
    division.setZeroCutListener(cuts::add);
    store.impose(division);
    store.consistency();
    assertThat(cuts).isNotEmpty();
    assertThat(division.divisorMayHoldUnderflow()).isTrue();

    // the division imposed first cuts the divisor before it is known as the result of an exp
    cuts.clear();
    store = new Store();
    p2 = new FloatVar(store, "p2", -799.5, -798.5);
    q2 = new FloatVar(store, "q2", 0, 1);
    r = new FloatVar(store, "r", 0, 1000);
    division = new PdivQeqR(new FloatVar(store, "n", 0, 1e-300), q2, r);
    division.setZeroCutListener(cuts::add);
    store.impose(division);
    store.consistency();
    assertThat(cuts).isNotEmpty();
    assertThat(division.divisorMayHoldUnderflow()).isFalse();
    store.impose(new ExpPeqR(p2, q2));
    assertThat(division.divisorMayHoldUnderflow()).isTrue();
    // the cut makes the exp fail; its argument still reaches below -744.4
    assertThat(store.consistency()).isFalse();
    assertThat(division.divisorMayHaveUnderflowed()).isTrue();

    // products of factors away from 0 imposed after the cut
    store = new Store();
    FloatVar f1 = new FloatVar(store, "f1", 1e-200, 1e-200);
    FloatVar g1 = new FloatVar(store, "g1", 0, 1);
    FloatVar f2 = new FloatVar(store, "f2", 2e-200, 2e-200);
    FloatVar g2 = new FloatVar(store, "g2", 0, 1);
    division = new PdivQeqR(g1, g2, new FloatVar(store, "r", 0, 1000));
    store.impose(division);
    assertThat(store.consistency()).isTrue();
    store.impose(new PmulQeqR(f1, f1, g1));
    store.impose(new PmulQeqR(f2, f2, g2));
    assertThat(store.consistency()).isFalse();
    assertThat(division.divisorMayHaveUnderflowed()).isTrue();

    cuts.clear();
    store = new Store();
    FloatVar x1 = new FloatVar(store, "x1", 1e-200, 1e-200);
    FloatVar x2 = new FloatVar(store, "x2", 2e-200, 2e-200);
    FloatVar z1 = new FloatVar(store, "z1", 0, 1);
    FloatVar z2 = new FloatVar(store, "z2", 0, 1);
    r = new FloatVar(store, "r", 0, 1000);
    store.impose(new PmulQeqR(x1, x1, z1));
    store.impose(new PmulQeqR(x2, x2, z2));
    division = new PdivQeqR(z1, z2, r);
    division.setZeroCutListener(cuts::add);
    store.impose(division);
    store.consistency();
    assertThat(cuts).isNotEmpty();
    assertThat(division.divisorMayHoldUnderflow()).isTrue();

    // the divisor x is a factor, not a result: the cut is no underflow and the failure stands
    cuts.clear();
    store = new Store();
    FloatVar x = new FloatVar(store, "x", 0, 1);
    FloatVar y = new FloatVar(store, "y", 0, 1);
    FloatVar z = new FloatVar(store, "z", 5, 1000);
    store.impose(new PmulQeqR(x, x, y));
    division = new PdivQeqR(y, x, z);
    division.setZeroCutListener(cuts::add);
    store.impose(division);
    assertThat(store.consistency()).isFalse();
    assertThat(cuts).isNotEmpty();
    assertThat(division.divisorMayHoldUnderflow()).isFalse();
    assertThat(division.divisorMayHaveUnderflowed()).isFalse();
  }

  /**
   * Far from zero sin and cos located their extrema in doubles, padded by 4 ulps of the argument,
   * so an extremum a few ulps outside p counted as inside and q kept 1 or -1: wrong optima and
   * solutions of unsatisfiable models. The signs of the derivative at the bounds decide it now.
   */
  @Test
  public void trigExtremumJustOutsideHugeDomainIsNotContained() {
    // exact sin over the box: 0.71055282587177902..0.79273546691063158
    double sinMin = -652844726334388.875;
    double sinMax = -652844726334388.75;
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", sinMin, sinMax);
    FloatVar q = new FloatVar(store, "q", -1, 1);
    store.impose(new SinPeqR(x, q));
    assertThat(store.consistency()).isTrue();
    assertThat(q.max()).isBetween(0.7927354669106315, 0.79273546691064);
    assertThat(q.min()).isBetween(0.71055282587177, 0.710552825871779);

    store = new Store();
    x = new FloatVar(store, "x", sinMin, sinMax);
    q = new FloatVar(store, "q", 0.9, 1);
    store.impose(new SinPeqR(x, q));
    assertThat(store.consistency()).isFalse();

    // exact cos over the box: -0.99957346841843216..0.99992042399897071, the minimum of cos lies
    // 0.029 (3.7 ulps) beyond the upper bound
    double cosMin = -66535699609302.625;
    double cosMax = -66535699609299.5;
    store = new Store();
    x = new FloatVar(store, "x", cosMin, cosMax);
    q = new FloatVar(store, "q", -1, 1);
    store.impose(new CosPeqR(x, q));
    assertThat(store.consistency()).isTrue();
    assertThat(q.min()).isBetween(-0.99957346841844, -0.99957346841843);

    store = new Store();
    x = new FloatVar(store, "x", cosMin, cosMax);
    q = new FloatVar(store, "q", -1, -0.9999);
    store.impose(new CosPeqR(x, q));
    assertThat(store.consistency()).isFalse();

    // a maximum of sin inside a 2-ulp box at 1e15 still gives 1
    store = new Store();
    x = new FloatVar(store, "x", 999999999999999.375, 999999999999999.625);
    q = new FloatVar(store, "q", -1, 1);
    store.impose(new SinPeqR(x, q));
    assertThat(store.consistency()).isTrue();
    assertThat(q.max()).isEqualTo(1.0);
    assertThat(q.min()).isLessThanOrEqualTo(0.9865981439752312);
  }

  /**
   * Float Min and Max with one variable at several positions (g = min(x, x), as FlatZinc posts
   * float_min(x, x, g)) pushed no bound of g back to x, since every position counted as a candidate
   * of its own; floor(g) and ceil(2x) then took different points of the box of x.
   */
  @Test
  public void testFloatMinMaxRepeatedVariableBoundsGoBack() {
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", -2.25, 3.1875);
    FloatVar g = new FloatVar(store, "g", -1000, 1000);
    store.impose(new Min(new FloatVar[] {x, x}, g));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    g.domain.in(store.level, g, -1.5, 0.5);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-1.5);
    assertThat(x.max()).isEqualTo(0.5);

    store = new Store();
    x = new FloatVar(store, "x", -2.25, 3.1875);
    g = new FloatVar(store, "g", -1000, 1000);
    store.impose(new Max(new FloatVar[] {x, x}, g));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    g.domain.in(store.level, g, 0.25, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(0.25);
    assertThat(x.max()).isEqualTo(1.0);

    store = new Store();
    x = new FloatVar(store, "x", -2.25, 3.1875);
    FloatVar y = new FloatVar(store, "y", 5, 6);
    FloatVar h = new FloatVar(store, "h", -1000, 1000);
    store.impose(new Min(new FloatVar[] {x, y, x}, h));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    h.domain.in(store.level, h, -1, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-1.0);
    assertThat(x.max()).isEqualTo(2.0);
  }

  /**
   * A singleton float domain, one interval within the precision, is a value and stays one interval:
   * the search takes its variable as fixed for good. float_ne removed a value from inside it at the
   * level of its last change (a new level failed), and an intersection with a domain with a hole
   * split it, which left two intervals that are no singleton: under -f a solution then had a float
   * variable that SimpleSolutionListener found not grounded (float_times(x1, 0.5, x2), float_ne(x2,
   * x1) at a float_search precision of 1e-6). Removing a value or a range inside it now fails, as
   * it did at a new level, and an intersection keeps its hull.
   */
  @Test
  void aSingletonFloatDomainStaysOneInterval() {
    double base = 1.0;
    double top = base + 1e-12;
    double inside = base + 5e-13;

    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", 0.0, 2.0);
    store.setLevel(1);
    x.domain.in(store.level, x, base, top);
    assertThat(x.singleton()).isTrue();
    assertThatThrownBy(() -> x.domain.inComplement(store.level, x, inside))
        .isInstanceOf(FailException.class);
    assertThat(x.singleton()).isTrue();

    Store other = new Store();
    FloatVar y = new FloatVar(other, "y", 0.0, 2.0);
    other.setLevel(1);
    y.domain.in(other.level, y, base, top);
    assertThatThrownBy(() -> y.domain.inComplement(other.level, y, base + 2e-13, base + 8e-13))
        .isInstanceOf(FailException.class);

    Store third = new Store();
    FloatVar z = new FloatVar(third, "z", 0.0, 2.0);
    third.setLevel(1);
    z.domain.in(third.level, z, base, top);
    FloatIntervalDomain holed = new FloatIntervalDomain(0.0, base + 2e-13);
    holed.unionAdapt(base + 8e-13, 2.0);
    for (int level = 1; level <= 2; level++) {
      third.setLevel(level);
      z.domain.in(third.level, z, holed);
      assertThat(z.singleton()).isTrue();
      assertThat(z.min()).isEqualTo(base);
      assertThat(z.max()).isEqualTo(top);
    }
  }

  /**
   * Two variables fixed within the precision of each other are equal, so w x - w y != 0 fails, as
   * PneqQ does, and the reified equality is true, with the precision as tolerance for every w. The
   * bounds of 2 x - 2 y spanned 2e-11, wider than the precision, so x - y != 0 was accepted on x
   * and y fixed by x = y.
   */
  @Test
  void floatsFixedEqualWithinThePrecisionFailALinearDisequality() {
    double base = 1.0;
    double top = base + 5e-12;
    for (double weight : new double[] {1.0, 2.0, 0.1, 1e9}) {
      Store store = new Store();
      FloatVar x = new FloatVar(store, "x", base, top);
      FloatVar y = new FloatVar(store, "y", base, top);
      assertThat(x.singleton()).isTrue();
      store.impose(new PeqQ(x, y));
      store.impose(
          new LinearFloat(new FloatVar[] {x, y}, new double[] {weight, -weight}, "!=", 0.0));
      assertThat(store.consistency()).as("weight %s", weight).isFalse();

      Store other = new Store();
      FloatVar p = new FloatVar(other, "p", base, top);
      FloatVar q = new FloatVar(other, "q", base, top);
      IntVar b = new IntVar(other, "b", 0, 1);
      other.impose(new PeqQ(p, q));
      other.impose(
          new Reified(
              new LinearFloat(
                  new FloatVar[] {p, q}, new double[] {weight, -weight}, "==", 0.0, true),
              b));
      assertThat(other.consistency()).isTrue();
      assertThat(b.dom().toString()).as("weight %s", weight).isEqualTo("1");
    }
    // the tolerance is the precision, not scaled by the weights: a nonzero sum keeps its answer
    Store store = new Store();
    FloatVar x = new FloatVar(store, "x", base, top);
    FloatVar y = new FloatVar(store, "y", base, top);
    store.impose(new PeqQ(x, y));
    store.impose(new LinearFloat(new FloatVar[] {x, y}, new double[] {1e9, -1e9}, "!=", 0.001));
    assertThat(store.consistency()).isTrue();

    // the same answer whether the point x is fixed before the row (folded into its sum) or after
    for (boolean before : new boolean[] {true, false}) {
      Store s = new Store();
      FloatVar p = new FloatVar(s, "p", 0.0, 2.0);
      FloatVar q = new FloatVar(s, "q", base, top);
      if (before) {
        s.impose(new PeqC(p, base));
      }
      s.impose(new LinearFloat(new FloatVar[] {p, q}, new double[] {2.0, -2.0}, "!=", 0.0, true));
      if (!before) {
        s.impose(new PeqC(p, base));
      }
      assertThat(s.consistency()).as("fixed before %s", before).isFalse();
    }

    // apart within the precision (disjoint): the equality is false, the disequality true
    Store apart = new Store();
    FloatVar u = new FloatVar(apart, "u", base, base + 3e-12);
    FloatVar v = new FloatVar(apart, "v", base + 5e-12, base + 8e-12);
    IntVar b1 = new IntVar(apart, "b1", 0, 1);
    IntVar b2 = new IntVar(apart, "b2", 0, 1);
    FloatVar[] uv = {u, v};
    apart.impose(new Reified(new LinearFloat(uv, new double[] {2.0, -2.0}, "==", 0.0, true), b1));
    apart.impose(new Reified(new LinearFloat(uv, new double[] {2.0, -2.0}, "!=", 0.0, true), b2));
    assertThat(apart.consistency()).isTrue();
    assertThat(b1.dom().toString()).isEqualTo("0");
    assertThat(b2.dom().toString()).isEqualTo("1");
  }

  /**
   * A copy of a LinearFloat answers as the original: the copy is built from the variables left
   * after the fixed ones were folded into the sum, and it took 2 x - 2 y + z == 0 with z fixed to 0
   * for the pair 2 x - 2 y == 0 that the original was not, so --presolve on, which works on copies,
   * changed the optimum of a model.
   */
  @Test
  void aLinearFloatCopyAnswersAsTheOriginal() {
    double base = 1.0;
    double top = base + 5e-12;
    List<BiFunction<Store, FloatVar[], FloatVar[]>> rows =
        List.of(
            (store, xy) -> new FloatVar[] {xy[0], xy[1]},
            (store, xy) -> new FloatVar[] {xy[0], xy[1], new FloatVar(store, "z", 0.0, 0.0)},
            (store, xy) -> new FloatVar[] {xy[0], xy[1], new FloatVar(store, "z", 3.0, 3.0)},
            (store, xy) -> new FloatVar[] {xy[0], xy[1], xy[0]},
            (store, xy) -> new FloatVar[] {xy[0], xy[1], new FloatVar(store, "z", 0.0, 5.0)});
    double[][] weights = {{2, -2}, {2, -2, 1}, {2, -2, 1}, {1, -2, 1}, {2, -2, 0}};
    double[] sums = {0.0, 0.0, 3.0, 0.0, 0.0};
    double[][] boxes = {{base, top, base, top}, {base + 2e-12, base + 2e-12, base, top}};
    for (int r = 0; r < rows.size(); r++) {
      for (double[] box : boxes) {
        for (String rel : new String[] {"!=", "=="}) {
          String[] answers = new String[2];
          for (int k = 0; k < 2; k++) {
            Store store = new Store();
            FloatVar[] xy = {
              new FloatVar(store, "x", box[0], box[1]), new FloatVar(store, "y", box[2], box[3])
            };
            LinearFloat row =
                new LinearFloat(rows.get(r).apply(store, xy), weights[r], rel, sums[r], true);
            Store target = store;
            if (k == 1) {
              Store copyStore = new Store();
              Map<Var, Var> copies = new IdentityHashMap<>();
              row =
                  row.copy(
                      new VarMap() {
                        @Override
                        public Store target() {
                          return copyStore;
                        }

                        @Override
                        @SuppressWarnings("unchecked")
                        public <V extends Var> V get(V v) {
                          return (V)
                              copies.computeIfAbsent(
                                  v,
                                  u ->
                                      new FloatVar(
                                          copyStore,
                                          u.id(),
                                          ((FloatVar) u).min(),
                                          ((FloatVar) u).max()));
                        }
                      });
              target = copyStore;
            }
            String answer = row.satisfied() + " " + row.notSatisfied();
            target.impose(row);
            answers[k] = answer + " " + target.consistency();
          }
          assertThat(answers[1]).as("row %d %s box %s", r, rel, box[0]).isEqualTo(answers[0]);
        }
      }
    }
  }
}
