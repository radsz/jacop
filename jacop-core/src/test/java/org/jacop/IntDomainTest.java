/*
 * IntDomainTest.java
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

package org.jacop;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.mockito.Mockito.never;
import static org.mockito.Mockito.verify;

import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.time.Duration;
import java.util.Arrays;
import java.util.Collection;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.TreeSet;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XneqC;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.core.AffineView;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.SmallDenseDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.extension.ExtendWith;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.mockito.Mock;
import org.mockito.junit.jupiter.MockitoExtension;

/**
 * Tests to test different domain operations for IntDomains in particular SmallDenseDomain and
 * IntervalDomain.
 *
 * @author Mariusz Świerkot and Radoslaw Szymanek
 * @version 5.0
 */
@ExtendWith(MockitoExtension.class)
class IntDomainTest {

  private Method prepareMethod;
  private @Mock IntVar v;
  private IntDomain intDomain;

  static Collection<String> parametricTest() {
    return Arrays.asList("prepareSmallDenseDomain", "prepareIntervalDomain");
  }

  private void setupPrepareMethod(String prepareMethodName) throws NoSuchMethodException {
    prepareMethod = this.getClass().getMethod(prepareMethodName, int[].class);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testContains(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});

    assertThat(testedDomain.contains(createDomain(new Interval(0, 0)))).isFalse();
    assertThat(testedDomain.contains(createDomain(new Interval(1, 1)))).isTrue();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {-3, 4, 5, 5, 9, 10}});

    assertThat(testedDomain.contains(createDomain(new Interval(1, 2), new Interval(6, 6))))
        .isFalse();
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testComplement(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);
    IntDomain testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.complement())
        .hasToString("{" + IntDomain.MIN_INT + "..0, 4, 8..11, 19.." + IntDomain.MAX_INT + "}");
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testGetElementAt(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);
    IntDomain testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    assertThat(testedDomain.getElementAt(0)).isOne();
    assertThat(testedDomain.getElementAt(1)).isEqualTo(2);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testIntersect(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});

    IntDomain goldenResultDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {2, 2}});
    assertThat(testedDomain.intersect(2, 3)).hasToString(goldenResultDomain.toString());

    goldenResultDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    assertThat(testedDomain.intersect(0, 25)).hasToString(goldenResultDomain.toString());

    goldenResultDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    assertThat(testedDomain.intersect(1, 2)).hasToString(goldenResultDomain.toString());

    testedDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(2, 4)))).isZero();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    goldenResultDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {2, 3, 5, 7, 12, 14}});
    assertThat(testedDomain.intersect(2, 14)).hasToString(goldenResultDomain.toString());

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    goldenResultDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {15, 15}});
    assertThat(testedDomain.intersect(15, 15)).hasToString(goldenResultDomain.toString());
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testIntersectAdapt(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(2, 4)))).isZero();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(14, 20)))).isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(2, 6)))).isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(2, 6), new Interval(8, 15))))
        .isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(0, 0), new Interval(20, 28))))
        .isZero();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(
            testedDomain.intersectAdapt(
                createDomain(new Interval(2, 2), new Interval(5, 5), new Interval(20, 25))))
        .isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(
            testedDomain.intersectAdapt(
                createDomain(new Interval(1, 3), new Interval(5, 5), new Interval(20, 25))))
        .isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(
            testedDomain.intersectAdapt(
                createDomain(new Interval(1, 3), new Interval(5, 5), new Interval(13, 18))))
        .isEqualTo(2);

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(4, 9)))).isOne();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(0, 0)))).isZero();

    testedDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(0, 0), new Interval(2, 2))))
        .isZero();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(2, 2)).isZero();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(0, 0)).isZero();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(1, 9)).isOne();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(0, 26)).isEqualTo(-1);

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(28, 45)).isZero();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(-4, 3), new Interval(9, 18))))
        .isOne();

    testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.intersectAdapt(createDomain(new Interval(-4, 1)))).isOne();
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testIsIntersecting(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.isIntersecting(28, 45)).isFalse();
    assertThat(testedDomain.isIntersecting(0, 0)).isTrue();
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testSubtract(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain testedDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    IntDomain goldenResultDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.subtract(1, 3)).hasToString(goldenResultDomain.toString());

    goldenResultDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {1, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26}});
    assertThat(testedDomain.subtract(0, 0)).hasToString(goldenResultDomain.toString());

    goldenResultDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {0, 0}});
    assertThat(testedDomain.subtract(1, 26)).hasToString(goldenResultDomain.toString());

    goldenResultDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {0, 6}});
    assertThat(testedDomain.subtract(8, 26)).hasToString(goldenResultDomain.toString());
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testNextValue(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);

    IntDomain goldenResultDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(goldenResultDomain.nextValue(3)).isEqualTo(5);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testPreviousValue(String prepareMethodName) throws Exception {
    setupPrepareMethod(prepareMethodName);
    IntDomain goldenResultDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 12, 18}});
    assertThat(goldenResultDomain.previousValue(2)).isOne();
  }

  @BeforeEach
  void setUp() {
    intDomain = new IntervalDomain();
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    intDomain.inComplement(100, v, 2);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval2(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    intDomain.inComplement(100, v, 1);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval3(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 1);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval4(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval5(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval6(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval7(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 5, 7, 10}});
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval8(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 5, 7, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval9(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {5, 5, 7, 7}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval10(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 9, 20}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval11(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 9, 20}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 1);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval12(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 9, 20}});
    intDomain.inComplement(100, v, 1);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval13(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7, 9, 20}});
    intDomain.inComplement(100, v, 7);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval14(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {0, 0, 2, 2}});
    intDomain.inComplement(100, v, 0);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval15(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 5}});
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.MAX_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval16(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 5, 7, 9, 11, 20}});
    intDomain.inComplement(100, v, 7);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval17(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 10);

    verify(v).domainHasChanged(IntDomain.MAX_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval18(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 5}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.MAX_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval19(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 3, 5, 7}});
    intDomain.inComplement(100, v, 7);

    verify(v).domainHasChanged(IntDomain.MAX_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval20(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2);
    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval21(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10, 12, 12}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval22(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);
    intDomain =
        (IntDomain)
            prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10, 12, 12, 15, 22}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval23(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 1, 2);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval24(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 15}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5, 5);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval25a(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10, 12, 33}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 11);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval25b(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 20}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 11);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testintervalNoEventGenerated(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 1, 12, 20}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 11);

    verify(v, never()).domainHasChanged(IntDomain.ANY);
    verify(v, never()).domainHasChanged(IntDomain.BOUND);
    verify(v, never()).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval27(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {3, 6}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 4);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval28(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain)
            prepareMethod.invoke(
                this, new Object[] {new int[] {1, 20, 22, 24, 26, 28, 30, 32, 34, 36}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 11);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval29(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {3, 6}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 2, 5);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval30(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.inComplement(100, v, 1, 2);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval31(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.inComplement(100, v, 2, 4);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval32(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.inComplement(100, v, 2, 11);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval33(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 20}});
    intDomain.inComplement(100, v, 2, 11);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval34(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {3, 6}});
    intDomain.inComplement(100, v, 2, 4);

    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval35(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {3, 5}});
    intDomain.inComplement(100, v, 2, 4);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval36(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.inComplement(100, v, 1, 9);

    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval37(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {10, 20, 30, 40}});
    intDomain.inComplement(100, v, 25, 50);

    verify(v).domainHasChanged(IntDomain.MAX_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval38(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {10, 20, 30, 40}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5, 35);
    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval39(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {10, 20, 30, 40}});
    intDomain.inComplement(100, v, 5, 11);
    verify(v).domainHasChanged(IntDomain.MIN_EVENT);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval40(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {10, 20}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 11, 41);
    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval41(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {0, 0, 3, 6, 7, 18}});
    intDomain.inComplement(100, v, 2, 4);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval42(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {18, 20, 22, 23}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 18, 22);
    verify(v).domainHasChanged(IntDomain.GROUND);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval43(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain =
        (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {0, 0, 4, 4, 16, 26}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 5, 17);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  @ParameterizedTest
  @MethodSource("parametricTest")
  void testinterval44(String prepareMethodName)
      throws InvocationTargetException, IllegalAccessException, NoSuchMethodException {
    setupPrepareMethod(prepareMethodName);

    intDomain = (IntDomain) prepareMethod.invoke(this, new Object[] {new int[] {1, 2, 4, 10}});
    intDomain.setStamp(100);
    intDomain.inComplement(100, v, 3, 6);

    verify(v).domainHasChanged(IntDomain.ANY);
  }

  private IntDomain createDomain(Interval... intervals) {
    IntDomain result = new IntervalDomain();

    for (Interval interval : intervals) {
      result.addDom(new IntervalDomain(interval.min(), interval.max()));
    }

    return result;
  }

  @Test
  void addDomBeyondTheSpanOfABitSetDomainChangesTheRepresentation() {
    // IntVar(store, min, max) gives a SmallDenseDomain for at most 64 values, and adding a value
    // further away threw IllegalArgumentException instead of choosing a wider representation.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    x.addDom(100, 100);
    assertThat(x.dom()).hasToString("{0..10, 100}");
    assertThat(x.dom().domainId()).isEqualTo(IntDomain.LAZY_BIT_SET_DOMAIN_ID);

    IntVar y = new IntVar(store, "y", 0, 3);
    IntervalDomain far = new IntervalDomain(70, 71);
    far.unionAdapt(200_000, 200_000);
    y.addDom(far);
    assertThat(y.dom()).hasToString("{0..3, 70..71, 200000}");
    assertThat(y.dom().domainId()).isEqualTo(IntDomain.LAZY_BIT_SET_DOMAIN_ID);

    // a LazyBitSetDomain is not grown to a bit set of a million values either; it keeps ranges
    IntVar z = new IntVar(store, "z", 0, 100);
    z.addDom(-1_000_000, -1_000_000);
    assertThat(z.dom()).hasToString("{-1000000, 0..100}");
    assertThat(z.dom().domainId()).isEqualTo(IntDomain.LAZY_BIT_SET_DOMAIN_ID);

    store.impose(new XneqC(x, 100));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom()).hasToString("{0..10}");
  }

  @Test
  void cachedSizeFollowsChangesAndBacktracking() {
    // IntVar keeps the size of its domain once counted; holes (ANY), bound changes and
    // backtracking must each make it count again, for every domain class
    Store store = new Store();
    IntDomain[] domains = {
      new IntervalDomain(0, 200), new SmallDenseDomain(0, 50), new IntervalDomain(-1000, 1000)
    };
    for (IntDomain d : domains) {
      IntVar x = new IntVar(store, "x" + d.getSize(), d);
      int n = x.getSize();
      store.setLevel(store.level + 1);
      x.domain.inComplement(store.level, x, 10);
      assertThat(x.getSize()).isEqualTo(n - 1);
      x.domain.in(store.level, x, 5, 40);
      assertThat(x.getSize()).isEqualTo(35);
      store.setLevel(store.level + 1);
      x.domain.inComplement(store.level, x, 20);
      assertThat(x.getSize()).isEqualTo(34);
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      assertThat(x.getSize()).isEqualTo(35);
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      assertThat(x.getSize()).isEqualTo(n).isEqualTo(x.dom().getSize());
    }
  }

  @Test
  void viewSizeFollowsItsBase() {
    // a view gets no events of its own: its size must come from the base, not from a cached count
    Store store = new Store();
    IntVar base = new IntVar(store, "base", 0, 100);
    IntVar view = new AffineView(store, "view", base, 3, 1);
    assertThat(view.getSize()).isEqualTo(101);
    store.setLevel(store.level + 1);
    base.domain.in(store.level, base, 10, 20);
    base.domain.inComplement(store.level, base, 15);
    assertThat(view.getSize()).isEqualTo(10);
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    assertThat(view.getSize()).isEqualTo(101);
  }

  @Test
  void intervalEnumerationPastEndThrows() {
    IntervalDomain domain = new IntervalDomain(1, 3);
    domain.unionAdapt(5, 6);
    IntervalEnumeration enumer = domain.intervalEnumeration();
    Interval first = enumer.nextElement();
    assertThat(new int[] {first.min(), first.max()}).containsExactly(1, 3);
    Interval second = enumer.nextElement();
    assertThat(new int[] {second.min(), second.max()}).containsExactly(5, 6);
    assertThat(enumer.hasMoreElements()).isFalse();
    assertThatThrownBy(enumer::nextElement).isInstanceOf(NoSuchElementException.class);
  }

  @Test
  void valueEnumerationPastEndThrows() {
    IntervalDomain domain = new IntervalDomain(1, 2);
    domain.unionAdapt(4, 4);
    ValueEnumeration enumer = domain.valueEnumeration();
    assertThat(enumer.nextElement()).isEqualTo(1);
    assertThat(enumer.nextElement()).isEqualTo(2);
    assertThat(enumer.nextElement()).isEqualTo(4);
    assertThat(enumer.hasMoreElements()).isFalse();
    assertThatThrownBy(enumer::nextElement).isInstanceOf(NoSuchElementException.class);
  }

  @Test
  void maxOfEmptyIntervalDomainThrows() {
    IntervalDomain domain = new IntervalDomain();
    assertThatThrownBy(domain::max).isInstanceOf(IllegalStateException.class);
  }

  @Test
  void smallDenseDomainIntervalOutOfRangeThrows() {
    SmallDenseDomain domain = new SmallDenseDomain(1, 3);
    domain.unionAdapt(5, 6);
    assertThat(domain.leftElement(1)).isEqualTo(5);
    assertThat(domain.rightElement(1)).isEqualTo(6);
    assertThatThrownBy(() -> domain.leftElement(2)).isInstanceOf(IndexOutOfBoundsException.class);
  }

  @Test
  void subtractDomainUsesAllIntervals() {
    IntervalDomain domain = new IntervalDomain(1, 10);
    IntervalDomain removed = new IntervalDomain(2, 3);
    removed.unionAdapt(7, 8);
    assertThat(domain.subtract(removed).toString()).isEqualTo("{1, 4..6, 9..10}");
  }

  @Test
  void unionAdaptInAnyOrderMatchesTheValues() {
    Random random = new Random(7);
    for (int run = 0; run < 500; run++) {
      IntervalDomain domain = new IntervalDomain();
      TreeSet<Integer> values = new TreeSet<>();
      for (int step = 0; step < 40; step++) {
        int min = random.nextInt(200) - 100;
        int max = min + random.nextInt(random.nextBoolean() ? 3 : 30);
        domain.unionAdapt(min, max);
        for (int localV = min; localV <= max; localV++) {
          values.add(localV);
        }
        IntervalDomain expected = new IntervalDomain();
        for (int localV : values) {
          expected.unionAdapt(localV, localV);
        }
        assertThat(domain.checkInvariants()).isNull();
        assertThat(domain.getSize()).isEqualTo(values.size());
        assertThat(domain.toString()).isEqualTo(expected.toString());
      }
    }
  }

  @Test
  void intersectAdaptWithSmallDenseDomainAcrossWideGaps() {
    // the gaps before 60 and 116 are 64 values or more away from the small dense domain
    IntervalDomain domain = new IntervalDomain(-61, -34);
    domain.unionAdapt(60, 85);
    domain.unionAdapt(116, 130);
    domain.intersectAdapt(new SmallDenseDomain(-7, 11));
    assertThat(domain.isEmpty()).isTrue();
  }

  @Test
  void unionOfSmallDenseDomainsSpanningMoreThan64Values() {
    SmallDenseDomain low = new SmallDenseDomain(0, 10);
    SmallDenseDomain high = new SmallDenseDomain(100, 110);
    assertThat(low.union(high).toString()).isEqualTo("{0..10, 100..110}");
    assertThat(high.union(low).toString()).isEqualTo("{0..10, 100..110}");
    assertThat(low.union(new IntervalDomain(100, 110)).toString()).isEqualTo("{0..10, 100..110}");
  }

  /**
   * It is used by the reflection used by the parametrization parameters. It has to stay public.
   *
   * @param intervalList list of intervals where each two consequtive numbers specify the minimum
   *     and maximum of an interval.
   * @return prepared domain using SmallDenseDomain.
   */
  public IntDomain prepareSmallDenseDomain(int[] intervalList) {
    IntDomain domain;

    if (intervalList.length % 2 != 0) {
      throw new IllegalArgumentException(
          "List must have an even number of elements"
              + " since the domain is a list of intervals and each interval is denoted by two elements");
    }
    if (intervalList.length < 2) {
      throw new IllegalArgumentException(
          "List must have at least two elements since the domain"
              + " must have at least one interval and each interval is denoted by two integers.");
    }

    domain = new SmallDenseDomain(intervalList[0], intervalList[1]);
    for (int i = 2; i < intervalList.length; i += 2) {
      domain.addDom(new SmallDenseDomain(intervalList[i], intervalList[i + 1]));
    }

    return domain;
  }

  /**
   * It is used by the reflection used by the parametrization parameters. It has to stay public.
   *
   * @param intervalList list of intervals where each two consequtive numbers specify the minimum
   *     and maximum of an interval.
   * @return prepared domain using IntevalDomain.
   */
  public IntDomain prepareIntervalDomain(int[] intervalList) {
    IntDomain domain;

    if (intervalList.length % 2 != 0) {
      throw new IllegalArgumentException(
          "List must have an even number of elements"
              + " since the domain is a list of intervals and each interval is denoted by two elements");
    }
    if (intervalList.length < 2) {
      throw new IllegalArgumentException(
          "List must have at least two elements since the domain"
              + " must have at least one interval and each interval is denoted by two integers.");
    }

    domain = new IntervalDomain(intervalList[0], intervalList[1]);
    for (int i = 2; i < intervalList.length; i += 2) {
      domain.addDom(new IntervalDomain(intervalList[i], intervalList[i + 1]));
    }

    return domain;
  }

  @Test
  void intersectAdaptOfAnEmptyIntervalDomainLeavesItEmpty() {
    // the bounds of an empty domain were read at index -1 (ArrayIndexOutOfBoundsException)
    for (IntervalDomain empty :
        new IntervalDomain[] {new IntervalDomain(), new IntervalDomain(0)}) {
      assertThat(empty.intersectAdapt(1, 2)).isEqualTo(IntDomain.NONE);
      assertThat(empty.isEmpty()).isTrue();
    }
    assertThat(IntervalDomain.emptyDomain.intersectAdapt(0, 0)).isEqualTo(IntDomain.NONE);
    assertThat(IntervalDomain.emptyDomain.isEmpty()).isTrue();
  }

  @Test
  void intersectOfAnEmptyIntervalDomainIsANewDomain() {
    // an empty receiver returned itself, so changing the result changed the receiver
    IntervalDomain empty = new IntervalDomain();
    IntDomain byBounds = empty.intersect(1, 2);
    assertThat(byBounds).isNotSameAs(empty);
    assertThat(byBounds.isEmpty()).isTrue();
    byBounds.unionAdapt(1, 1);
    assertThat(empty.isEmpty()).isTrue();
  }

  @Test
  void smallDenseUnionAdaptOfMoreThan64ValuesIsRejectedAsDocumented() {
    // a run of more than 64 values read SEQ_ARRAY out of its bounds before the span check
    assertThatThrownBy(() -> new SmallDenseDomain().unionAdapt(-3, 100))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new SmallDenseDomain(1, 3).unionAdapt(-3, 100))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> SmallDenseDomain.emptyDomain.union(-3, 100))
        .isInstanceOf(IllegalArgumentException.class);
    assertThat(SmallDenseDomain.emptyDomain.isEmpty()).isTrue();
  }

  @Test
  void intVarBeyondMinIntMaxIntKeepsAllItsValues() {
    // a LazyBitSetDomain counted the values of MIN_VALUE..MAX_VALUE in an int: 0, an empty domain,
    // so any model over such a variable was unsatisfiable; wider spans than 2^31 got a negative
    // size
    int[][] ranges = {
      {Integer.MIN_VALUE, Integer.MAX_VALUE},
      {0, Integer.MAX_VALUE},
      {-2_000_000_000, 2_000_000_000},
      {IntDomain.MIN_INT - 1, IntDomain.MAX_INT + 1},
      {Integer.MAX_VALUE - 100, Integer.MAX_VALUE}
    };
    for (int[] range : ranges) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", range[0], range[1]);
      assertThat(x.dom().isEmpty()).as("%s..%s", range[0], range[1]).isFalse();
      assertThat(x.min()).isEqualTo(range[0]);
      assertThat(x.max()).isEqualTo(range[1]);
      assertThat((long) x.getSize())
          .isEqualTo(Math.min(Integer.MAX_VALUE, (long) range[1] - range[0] + 1));
      assertThat(x.dom().contains(range[1])).isTrue();
      int value = range[0] / 2 + range[1] / 2;
      x.domain.in(store.level, x, value, value);
      assertThat(x.value()).isEqualTo(value);
    }
    Store store0 = new Store();
    IntVar whole = new IntVar(store0, "whole", Integer.MIN_VALUE, Integer.MAX_VALUE);
    store0.impose(new XeqC(whole, 5));
    assertThat(store0.consistency()).isTrue();
    assertThat(whole.value()).isEqualTo(5);
    // widening a variable beyond the range keeps the values too
    Store store = new Store();
    IntVar y = new IntVar(store, "y", 0, 100);
    y.addDom(Integer.MAX_VALUE - 1, Integer.MAX_VALUE);
    y.addDom(Integer.MIN_VALUE, Integer.MIN_VALUE);
    assertThat(y.getSize()).isEqualTo(104);
    assertThat(y.dom().contains(Integer.MAX_VALUE)).isTrue();
    assertThat(y.dom().contains(Integer.MIN_VALUE)).isTrue();
    assertThatThrownBy(() -> new LazyBitSetDomain(Integer.MIN_VALUE, Integer.MAX_VALUE))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void lazyBitSetRemovesIntervalsEndingAtMaxValue() {
    // removing many intervals at once from holes kept as intervals moved past the last removed
    // interval with right + 1, which wraps at Integer.MAX_VALUE: the values stayed and the size
    // grew beyond the span
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 100_000);
    IntervalDomain removed = new IntervalDomain();
    for (int v = 1; v <= 9; v += 2) {
      removed.unionAdapt(v, v);
    }
    removed.unionAdapt(50_000, Integer.MAX_VALUE);
    x.domain.inComplement(store.level, x, removed);
    assertThat(x.max()).isEqualTo(49_999);
    assertThat(x.getSize()).isEqualTo(49_995);
    assertThat(x.dom().contains(50_000)).isFalse();
  }

  @Test
  void intervalDomainNextValueOfMinValue() {
    // iMin - 1 wrapped for an interval starting at Integer.MIN_VALUE, so the next value of
    // MIN_VALUE was MIN_VALUE itself
    IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE + 5);
    assertThat(d.nextValue(Integer.MIN_VALUE)).isEqualTo(Integer.MIN_VALUE + 1);
    d.unionAdapt(0, 3);
    assertThat(d.nextValue(Integer.MIN_VALUE)).isEqualTo(Integer.MIN_VALUE + 1);
    assertThat(d.nextValue(Integer.MIN_VALUE + 5)).isEqualTo(0);
  }

  @Test
  void intervalDomainSizeOfIntersectionBeyondTwoToThe31Saturates() {
    // hi - lo + 1 wrapped to a negative count for an interval of more than 2^31 values, which was
    // then counted as 0: MIN_VALUE..MAX_VALUE and -5..MAX_VALUE seemed to have no common value
    IntervalDomain whole = new IntervalDomain(Integer.MIN_VALUE, Integer.MAX_VALUE);
    assertThat(whole.sizeOfIntersection(new IntervalDomain(-5, Integer.MAX_VALUE)))
        .isEqualTo(Integer.MAX_VALUE);
    IntervalDomain twoParts = new IntervalDomain(Integer.MIN_VALUE, -10);
    twoParts.unionAdapt(10, Integer.MAX_VALUE);
    assertThat(whole.sizeOfIntersection(twoParts)).isEqualTo(Integer.MAX_VALUE);
    assertThat(twoParts.sizeOfIntersection(new IntervalDomain(-20, 20))).isEqualTo(22);
  }

  @Test
  void smallDenseDomainRejectsMoreThan64ValuesAtTheIntExtremes() {
    // the span checks max - min > 63 wrapped: MIN_VALUE..MAX_VALUE became the 64 values from
    // MIN_VALUE and a union reaching MIN_VALUE indexed SEQ_ARRAY out of its bounds; the constructor
    // had no check at all and made 0..100 the values 0..36
    assertThatThrownBy(() -> new SmallDenseDomain(Integer.MIN_VALUE, Integer.MAX_VALUE))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new SmallDenseDomain(0, 100))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(
            () ->
                new SmallDenseDomain(0, 5)
                    .setDomain(new IntervalDomain(Integer.MIN_VALUE, Integer.MAX_VALUE)))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new SmallDenseDomain(0, 40).union(Integer.MIN_VALUE, 3))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new SmallDenseDomain(0, 40).unionAdapt(Integer.MIN_VALUE, 3))
        .isInstanceOf(IllegalArgumentException.class);
    SmallDenseDomain top = new SmallDenseDomain(Integer.MAX_VALUE - 3, Integer.MAX_VALUE);
    assertThatThrownBy(() -> top.unionAdapt(Integer.MIN_VALUE, Integer.MIN_VALUE))
        .isInstanceOf(IllegalArgumentException.class);
    assertThat(new SmallDenseDomain(Integer.MAX_VALUE - 63, Integer.MAX_VALUE).getSize())
        .isEqualTo(64);
  }

  @Test
  void intervalDomainUpToMaxValueSubtractsALazyBitSet() {
    // the walk over the runs of the interval domain took to + 1 as "no value of the bit set after
    // this point", which wrapped for a run ending at Integer.MAX_VALUE and looped forever
    IntervalDomain upToMax = new IntervalDomain(60_259, Integer.MAX_VALUE);
    LazyBitSetDomain bits = new LazyBitSetDomain(-117_965, 117_883);
    IntDomain result =
        assertTimeoutPreemptively(Duration.ofSeconds(10), () -> upToMax.subtract(bits));
    assertThat(result.noIntervals()).isEqualTo(1);
    assertThat(result.min()).isEqualTo(117_884);
    assertThat(result.max()).isEqualTo(Integer.MAX_VALUE);
  }

  @Test
  void intervalDomainFromMinValueIntersectsALazyBitSet() {
    // the walk over the runs of the bit set started at nextValue(min - 1), which wrapped to
    // Integer.MAX_VALUE for a domain starting at Integer.MIN_VALUE and found no common value
    IntervalDomain fromMin = new IntervalDomain(Integer.MIN_VALUE, 5);
    fromMin.unionAdapt(9, 9);
    LazyBitSetDomain bits = new LazyBitSetDomain(0, 100);
    assertThat(fromMin.isIntersecting(bits)).isTrue();
    assertThat(new IntervalDomain(Integer.MIN_VALUE, -1).isIntersecting(bits)).isFalse();
    SmallDenseDomain dense = new SmallDenseDomain(0, 30);
    dense.subtractAdapt(3, 20);
    assertThat(fromMin.isIntersecting(dense)).isTrue();
  }

  @Test
  void smallDenseDomainNearMaxValueKeepsAndRemovesItsValues() {
    // minBound + 63 wrapped to a negative value when minBound > Integer.MAX_VALUE - 63: contains
    // answered false for every value above the wrap, x != c was ignored, an interval domain was
    // seen
    // as empty and the domain built from bits got a wrapped maximum
    int top = Integer.MAX_VALUE;
    SmallDenseDomain near = new SmallDenseDomain(top - 5, top);
    assertThat(near.contains(top)).isTrue();
    assertThat(near.contains(top - 5)).isTrue();
    assertThat(near.contains(Integer.MIN_VALUE)).isFalse();

    Store store = new Store();
    IntVar x = new IntVar(store, "x", new SmallDenseDomain(top - 5, top));
    x.domain.inComplement(store.level, x, top - 2);
    assertThat(x.dom().contains(top - 2)).isFalse();
    assertThat(x.getSize()).isEqualTo(5);

    IntervalDomain twoValues = new IntervalDomain(top - 4, top - 4);
    twoValues.unionAdapt(top, top);
    assertThat(x.dom().isIntersecting(twoValues)).isTrue();
    assertThat(x.dom().sizeOfIntersection(twoValues)).isEqualTo(2);
    assertThat(x.dom().contains(twoValues)).isTrue();

    SmallDenseDomain fromBits = new SmallDenseDomain(top - 63, -1L);
    assertThat(fromBits.max()).isEqualTo(top);
    assertThat(fromBits.getSize()).isEqualTo(64);
  }

  @Test
  void smallDenseDomainUpToMaxValueKeepsItsMaximumAfterRemovingInnerValues() {
    // the new maximum was previousValue(max + 1), and max + 1 wrapped to Integer.MIN_VALUE
    int top = Integer.MAX_VALUE;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", new SmallDenseDomain(top - 5, top));
    x.domain.inComplement(store.level, x, new IntervalDomain(top - 3, top - 2));
    assertThat(x.dom().max()).isEqualTo(top);
    assertThat(x.max()).isEqualTo(top);
    assertThat(x.getSize()).isEqualTo(4);
  }

  @Test
  void smallDenseDomainShiftedByAFarSmallDenseDomainFails() {
    // the distance between the two windows was an int difference, which wrapped for windows more
    // than Integer.MAX_VALUE apart and made the far window overlap this one
    Store store = new Store();
    IntVar z = new IntVar(store, "z", new SmallDenseDomain(-600_000_000, -599_999_990));
    SmallDenseDomain far = new SmallDenseDomain(2_000_000_000, 2_000_000_010);
    assertThatThrownBy(() -> z.domain.inShift(store.level, z, far, 0))
        .isInstanceOf(FailException.class);
  }

  @Test
  void smallDenseDomainAgainstFarDomainsDoesNotWrap() {
    // distances between this window and the values of the other domain were int differences,
    // which wrapped for values more than Integer.MAX_VALUE apart
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -536_870_853, -536_870_808);
    IntVar y = new IntVar(store, "y", 2_147_483_584, 2_147_483_627);
    assertThat(x.dom().isIntersecting(y.dom())).isFalse();
    assertThat(x.dom().intersect(y.dom()).isEmpty()).isTrue();
    assertThat(x.dom().subtract(y.dom()).getSize()).isEqualTo(x.getSize());
    // XeqY looped forever, each in() bringing back the values the other removed
    store.impose(new XeqY(x, y));
    assertTimeoutPreemptively(
        Duration.ofSeconds(10), () -> assertThat(store.consistency()).isFalse());

    SmallDenseDomain small = new SmallDenseDomain(-20, -5);
    assertThat(
            small
                .intersect(new IntervalDomain(-10, Integer.MAX_VALUE))
                .eq(new IntervalDomain(-10, -5)))
        .isTrue();
    assertThat(small.sizeOfIntersection(new IntervalDomain(-10, Integer.MAX_VALUE))).isEqualTo(6);

    // inShift with an interval domain reaching Integer.MAX_VALUE kept nothing
    Store store2 = new Store();
    IntVar z = new IntVar(store2, "z", new SmallDenseDomain(-536_870_910, -536_870_847));
    z.domain.inShift(store2.level, z, new IntervalDomain(-536_870_985, Integer.MAX_VALUE), 42);
    assertThat(z.getSize()).isEqualTo(64);
    // in() of a window at Integer.MIN_VALUE threw ArrayIndexOutOfBoundsException
    IntVar w =
        new IntVar(store2, "w", new SmallDenseDomain(Integer.MIN_VALUE, Integer.MIN_VALUE + 63));
    IntervalDomain mid = new IntervalDomain(71, 115);
    mid.unionAdapt(119, 167);
    assertThatThrownBy(() -> w.domain.in(store2.level, w, mid)).isInstanceOf(FailException.class);
  }

  @Test
  void smallDenseDomainIntersectAdaptReportsNoEventWhenNothingIsRemoved() {
    // with an interval domain or bounds that kept every value it reported ANY, or GROUND for a
    // singleton, as if values had been removed
    long bits = 0b1011L << 60;
    SmallDenseDomain d = new SmallDenseDomain(0, bits);
    assertThat(d.intersectAdapt(new IntervalDomain(-5, 20))).isEqualTo(IntDomain.NONE);
    assertThat(d.intersectAdapt(new BooleanVar(new Store()).dom())).isEqualTo(IntDomain.GROUND);
    assertThat(d.getSize()).isEqualTo(1);
    assertThat(d.intersectAdapt(new BooleanVar(new Store()).dom())).isEqualTo(IntDomain.NONE);
    assertThat(d.intersectAdapt(new IntervalDomain(0, 3))).isEqualTo(IntDomain.NONE);
    SmallDenseDomain e = new SmallDenseDomain(0, bits);
    IntervalDomain holes = new IntervalDomain(0, 0);
    holes.unionAdapt(3, 3);
    assertThat(e.intersectAdapt(holes)).isEqualTo(IntDomain.ANY);
    assertThat(e.getSize()).isEqualTo(2);
  }

  /**
   * Setting the domain of a view set the domain of its base without its bounds, so the base kept
   * its old bounds (a search then failed out of labeling), and without widening a base too small
   * for the new values (an IllegalArgumentException of SmallDenseDomain).
   */
  @Test
  void setDomainOfAViewSetsTheBaseAsItsOwnSetDomain() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar view = new AffineView(store, "v", x, 2, 1);
    view.setDomain(5, 9);
    assertThat(x.dom()).hasToString("{2..4}");
    assertThat(x.min()).isEqualTo(2);
    assertThat(x.max()).isEqualTo(4);
    assertThat(view.min()).isEqualTo(5);
    assertThat(view.getSize()).isEqualTo(3);
    view.setDomain(new IntervalDomain(7, 7));
    assertThat(x.singleton(3)).isTrue();
    IntVar y = new IntVar(store, "y", 0, 10);
    IntVar shifted = new AffineView(store, "w", y, 1, 0);
    shifted.setDomain(0, 100);
    assertThat(y.max()).isEqualTo(100);
    assertThat(shifted.max()).isEqualTo(100);
  }

  /**
   * Values added to the base of an affine view after the view was made were not checked against it:
   * 50000000 * 50 wrapped in int to a negative value of the view.
   */
  @Test
  void valuesAddedToTheBaseOfAViewMustFitTheView() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar view = new AffineView(store, "v", x, 50_000_000, 0);
    assertThatThrownBy(() -> x.addDom(50, 50)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> x.addDom(new IntervalDomain(50, 50)))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> x.setDomain(0, 50)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> x.setDomain(new IntervalDomain(-50, 0)))
        .isInstanceOf(IllegalArgumentException.class);
    assertThat(view.max()).isEqualTo(500_000_000);
    x.addDom(10, 10);
    x.setDomain(2, 6);
    assertThat(view.min()).isEqualTo(100_000_000);
  }

  @Test
  void unionOfDomainsBeyondTwoToTheThirtyOneValuesAddsTheValues() {
    // both sizes were saturated at Integer.MAX_VALUE, so the union was taken for no change
    IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, 0);
    assertThat(d.unionAdapt(new IntervalDomain(5, 10))).isEqualTo(IntDomain.ANY);
    assertThat(d.contains(7)).isTrue();
    assertThat(d.unionAdapt(new IntervalDomain(-5, 0))).isEqualTo(IntDomain.NONE);
  }

  @Test
  void refreshingTheBoundsOfAnAffineViewRefreshesItsBase() {
    // the domain of a view is its base's: a change in place followed by refreshBounds of the view,
    // as IntVar.domain asks, left the cached bounds of the base as they were
    Store store = new Store();
    IntVar base = new IntVar(store, "base", 0, 9);
    AffineView view = new AffineView(store, "view", base, 2, 1);
    view.dom().subtractAdapt(1);
    view.refreshBounds();
    assertThat(base.min()).isEqualTo(1);
    assertThat(view.min()).isEqualTo(3);
    view.dom().intersectAdapt(5, 9);
    view.refreshBounds();
    assertThat(base.min()).isEqualTo(2);
    assertThat(base.max()).isEqualTo(4);
    assertThat(view.max()).isEqualTo(9);
  }

  @Test
  void shiftedDomainsKeepTheValuesWhoseShiftIsAnInt() {
    // a value whose shift lies beyond Integer.MIN_VALUE..Integer.MAX_VALUE wrapped to the other end
    // of the range, so values with support at the extremes were removed
    int bottom = Integer.MIN_VALUE;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", new IntervalDomain(bottom, bottom + 5));
    IntervalDomain z = new IntervalDomain(bottom + 2, bottom + 3);
    z.unionAdapt(bottom + 7, bottom + 9);
    x.domain.inShift(store.level, x, z, -4);
    assertThat(x.min()).isEqualTo(bottom + 3);
    assertThat(x.max()).isEqualTo(bottom + 5);
    IntVar w = new IntVar(store, "w", new IntervalDomain(bottom, bottom + 5));
    w.domain.inShiftFast(store.level, w, new IntervalDomain(bottom + 2, bottom + 5), -4);
    assertThat(w.min()).isEqualTo(bottom);
    assertThat(w.max()).isEqualTo(bottom + 1);

    int top = Integer.MAX_VALUE;
    IntVar y = new IntVar(store, "y", new IntervalDomain(top - 30, top));
    IntervalDomain e = new IntervalDomain(top - 4, top - 3);
    e.unionAdapt(top - 1, top);
    y.domain.inShift(store.level, y, e, 3);
    assertThat(y.min()).isEqualTo(top - 1);
    assertThat(y.max()).isEqualTo(top);

    Store s = new Store();
    IntervalDomain da = new IntervalDomain(bottom, bottom + 1);
    da.unionAdapt(bottom + 3, bottom + 3);
    da.unionAdapt(bottom + 5, bottom + 5);
    IntVar a = new IntVar(s, "a", da);
    IntervalDomain db = new IntervalDomain(bottom, bottom);
    db.unionAdapt(bottom + 2, bottom + 5);
    IntVar b = new IntVar(s, "b", db);
    s.impose(new XplusCeqZ(a, 2, b));
    assertThat(s.consistency()).isTrue();
    assertThat(a.getSize()).isEqualTo(3);
  }

  @Test
  void affineViewStepsToTheImageOfABaseValueAtIntegerMinValue() {
    // nextValue and previousValue of an affine view marked "no base value" with
    // Integer.MIN_VALUE, which a base can hold: the view of {MIN_VALUE, -2e9} answered that no
    // value lies below the image of -2e9, nor above it for a negative factor
    Store store = new Store();
    IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE);
    d.unionAdapt(-2_000_000_000, -2_000_000_000);
    IntVar x = new IntVar(store, "x", d);
    int b = IntDomain.MIN_INT - Integer.MIN_VALUE;
    IntVar v = new AffineView(store, "v", x, 1, b);
    assertThat(v.dom().previousValue(-2_000_000_000 + b)).isEqualTo(IntDomain.MIN_INT);
    assertThat(v.dom().nextValue(IntDomain.MIN_INT)).isEqualTo(-2_000_000_000 + b);
    int c = IntDomain.MAX_INT + Integer.MIN_VALUE;
    IntVar w = new AffineView(store, "w", x, -1, c);
    assertThat(w.max()).isEqualTo(IntDomain.MAX_INT);
    assertThat(w.dom().nextValue(2_000_000_000 + c)).isEqualTo(IntDomain.MAX_INT);
    assertThat(w.dom().previousValue(IntDomain.MAX_INT)).isEqualTo(2_000_000_000 + c);
  }

  /**
   * The empty domains returned by subtract, intersect and recentDomainPruning are shared by the
   * whole JVM. unionAdapt, addDom or setDomain on such a result, or a variable created with
   * IntervalDomain.EMPTY and given values by addDom, changed it for every later caller: an empty
   * intersection then held values.
   */
  @Test
  void sharedEmptyDomainsStayEmpty() {
    IntDomain[] empties = {
      new SmallDenseDomain(1, 3).subtract(new IntervalDomain(0, 9)),
      new SmallDenseDomain(1, 3).subtract(0, 9),
      new IntervalDomain().subtract(0, 9),
      new SmallDenseDomain(1, 3).intersect(new IntervalDomain(5, 6)),
      IntervalDomain.EMPTY,
      SmallDenseDomain.emptyDomain
    };
    try {
      for (IntDomain empty : empties) {
        assertThat(empty.isEmpty()).isTrue();
        assertThatThrownBy(() -> empty.unionAdapt(7, 8))
            .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> empty.addDom(new IntervalDomain(20, 22)))
            .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> empty.setDomain(1, 2))
            .isInstanceOf(UnsupportedOperationException.class);
        // changes that leave it empty are allowed
        empty.addDom(new IntervalDomain());
        empty.intersectAdapt(1, 5);
        empty.subtractAdapt(3);
        assertThat(empty.isEmpty()).isTrue();
      }

      Store store = new Store();
      IntVar x = new IntVar(store, "x", IntervalDomain.EMPTY);
      x.addDom(1, 3);
      IntVar y = new IntVar(store, "y", SmallDenseDomain.emptyDomain);
      y.addDom(4, 5);
      assertThat(x.dom().eq(new IntervalDomain(1, 3))).isTrue();
      assertThat(y.dom().eq(new IntervalDomain(4, 5))).isTrue();

      // inShift of an interval domain by a small dense one (XplusCeqZ under lazy clause
      // generation) shifted their empty intersection, the shared empty domain, in place
      int min = SmallDenseDomain.emptyDomain.minBound;
      Store shifted = new Store();
      IntVar p = new IntVar(shifted, "p", 1, 3);
      IntVar q = new IntVar(shifted, "q", new IntervalDomain(100, 200));
      shifted.setLevel(1);
      assertThatThrownBy(() -> q.domain.inShift(1, q, p.domain, -50))
          .isInstanceOf(FailException.class);
      assertThat(SmallDenseDomain.emptyDomain.minBound).isEqualTo(min);

      assertThat(IntervalDomain.EMPTY.isEmpty()).isTrue();
      assertThat(SmallDenseDomain.emptyDomain.isEmpty()).isTrue();
      assertThat(new IntervalDomain(1, 3).intersect(new IntervalDomain(5, 6)).isEmpty()).isTrue();
      assertThat(new SmallDenseDomain(1, 3).subtract(new IntervalDomain(0, 9)).isEmpty()).isTrue();
    } finally {
      // without the protection, leave the shared domains empty for the other tests
      IntervalDomain.emptyDomain.clear();
      SmallDenseDomain.emptyDomain.clear();
    }
  }

  /**
   * A clone has room for the intervals it holds and one spare, not one interval more than its
   * source has room for. BoundSetDomain clones a bound at every new level and keeps the clones of
   * the levels below, so a capacity that grew by one per generation kept 8 k^2 bytes for a set
   * variable changed on k levels.
   */
  @Test
  void cloneLightCapacityFollowsTheIntervalsNotTheSourceCapacity()
      throws ReflectiveOperationException {
    Field bounds = IntervalDomain.class.getDeclaredField("bounds");
    bounds.setAccessible(true);
    int generations = 1000;

    IntervalDomain clone = new IntervalDomain(1, 10);
    for (int i = 0; i < generations; i++) {
      clone = clone.cloneLight();
    }
    assertThat(clone.eq(new IntervalDomain(1, 10))).isTrue();
    assertThat(((int[]) bounds.get(clone)).length).isLessThanOrEqualTo(2 * (clone.size + 2));

    // subtract(value) starts from cloneLight(); BoundSetDomain.inLubComplement chains it
    IntDomain lub = new IntervalDomain(1, 2 * generations);
    for (int v = 1; v <= generations; v++) {
      lub = lub.subtract(v);
    }
    assertThat(lub.eq(new IntervalDomain(generations + 1, 2 * generations))).isTrue();
    assertThat(((int[]) bounds.get(lub)).length).isLessThanOrEqualTo(2 * (lub.noIntervals() + 2));

    // a constraint imposed on a new level clones the domain of the variable for that level
    Store store = new Store();
    IntVar x = new IntVar(store, "x", new IntervalDomain(1, 10));
    for (int level = 1; level <= generations; level++) {
      store.setLevel(level);
      store.impose(new XneqY(x, new IntVar(store, 1, 10)));
    }
    assertThat(x.domain).isInstanceOf(IntervalDomain.class);
    IntervalDomain xDomain = (IntervalDomain) x.domain;
    assertThat(xDomain.eq(new IntervalDomain(1, 10))).isTrue();
    assertThat(((int[]) bounds.get(xDomain)).length).isLessThanOrEqualTo(2 * (xDomain.size + 2));
  }
}
