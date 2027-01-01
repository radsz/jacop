/*
 * DisjointConditional.java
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

package org.jacop.constraints;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.Store;

/**
 * DisjointConditional constraint assures that any two rectangles from a vector of rectangles does
 * not overlap in at least one direction. The execption from this rule is specified on the list of
 * tuple [recti, rectj, C], where recti and rectj are integers representing given rectangles
 * positions on the list of rectangles (starting from 1) and C is FDV 0..1. When C=1 then rectnagles
 * must not overlap otherwise the overlaping is not checked.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class DisjointConditional extends AbstractDiff {

  static final boolean TRACE = false;
  static final boolean TRACE_NARR = false;
  static boolean traceOn = TRACE;
  static boolean traceNarrOn = TRACE_NARR;
  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies what rectangles can conditionally overlap. */
  private ExclusiveList exclusionList = new ExclusiveList();

  List<IntVar>[] condVariables;
  DisjointCondVar[] evalRects;

  /**
   * It specifies a diff constraint.
   *
   * @param rectangles list of rectangles which can not overlap in at least one dimension.
   * @param exclusionList it is a list of exclusive items. Each item consists of two ints and a
   *     variable.
   * @param doProfile should the constraint compute and use the profile functionality.
   */
  public DisjointConditional(
      Rectangle[] rectangles, ExclusiveList exclusionList, boolean doProfile) {

    checkInputForNullness(
        new String[] {"rectangles", "exclusionList"}, rectangles, new Object[] {exclusionList});
    checkInput(rectangles, i -> i.dim == 2, "rectangle needs to have exactly two dimensions");

    this.queueIndex = 2;

    this.rectangles = Arrays.copyOf(rectangles, rectangles.length);

    this.doProfile = doProfile;
    this.exclusionList = new ExclusiveList();
    this.exclusionList.addAll(exclusionList);

    this.numberId = idNumber.incrementAndGet();

    setScope(
        Stream.concat(
            Rectangle.getStream(this.rectangles), exclusionList.stream().map(ExclusiveItem::cond)));
  }

  /**
   * It creates Disjoint conditional constraint.
   *
   * @param rectangles the rectangles within a constraint.
   * @param exceptionIndices a list of pairs of conditionally overlaping rectangles.
   * @param exceptionCondition a variable specifying if a corresponding pair is nonoverlapping.
   */
  public DisjointConditional(
      List<List<? extends IntVar>> rectangles,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition) {

    queueIndex = 2;

    int size = rectangles.getFirst().size();
    this.rectangles = new Rectangle[rectangles.size()];

    int i = 0;

    for (List<? extends IntVar> r : rectangles) {
      if (r.size() == size) {
        Rectangle rect = new Rectangle(r);
        this.rectangles[i] = rect;
        i++;
      } else {
        String s = "\nNot equal sizes of rectangle vectors in DisjointConditional";
        throw new IllegalArgumentException(s);
      }
    }
    if (size / 2 != 2) {
      String s = "\nRectangles of size > 2 not currently supported by DisjointConditional";
      throw new IllegalArgumentException(s);
    }

    addExceptions(exceptionIndices, exceptionCondition);

    numberId = idNumber.incrementAndGet();
    setScope(Stream.concat(Rectangle.getStream(this.rectangles), exceptionCondition.stream()));
  }

  /**
   * It creates Disjoint conditional constraint.
   *
   * @param rectangles the rectangles within a constraint.
   * @param exceptionIndices it specifies a list of pairs, where each pair specifies two rectangles
   *     which conditionally overlap.
   * @param exceptionCondition a variable specifying if a corresponding pair is nonoverlapping.
   * @param profile it specifies if the profiles are used and computed within the constraint.
   */
  public DisjointConditional(
      List<List<? extends IntVar>> rectangles,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition,
      boolean profile) {

    this(rectangles, exceptionIndices, exceptionCondition);
    doProfile = profile;
  }

  /**
   * It constructs a disjoint conditional constraint.
   *
   * @param o1 variables specifying the origin in the first dimension.
   * @param o2 variables specifying the origin in the second dimension.
   * @param l1 variables specifying the length in the first dimension.
   * @param l2 variables specifying the length in the second dimension.
   * @param exceptionIndices it specifies a list of pairs, where each pair specifies two rectangles
   *     which conditionally overlap.
   * @param exceptionCondition a variable specifying if a corresponding pair is nonoverlapping.
   */
  public DisjointConditional(
      List<? extends IntVar> o1,
      List<? extends IntVar> o2,
      List<? extends IntVar> l1,
      List<? extends IntVar> l2,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition) {

    this(
        o1.toArray(IntVar[]::new),
        o2.toArray(IntVar[]::new),
        l1.toArray(IntVar[]::new),
        l2.toArray(IntVar[]::new),
        exceptionIndices,
        exceptionCondition);
  }

  /**
   * It constructs a disjoint conditional constraint.
   *
   * @param o1 variables specifying the origin in the first dimension.
   * @param o2 variables specifying the origin in the second dimension.
   * @param l1 variables specifying the length in the first dimension.
   * @param l2 variables specifying the length in the second dimension.
   * @param exceptionIndices it specifies a list of pairs, where each pair specifies two rectangles
   *     which conditionally overlap.
   * @param exceptionCondition a variable specifying if a corresponding pair is nonoverlapping.
   * @param profile it specifies if the profiles are being computed and used within a constraint.
   */
  public DisjointConditional(
      List<? extends IntVar> o1,
      List<? extends IntVar> o2,
      List<? extends IntVar> l1,
      List<? extends IntVar> l2,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition,
      boolean profile) {

    this(o1, o2, l1, l2, exceptionIndices, exceptionCondition);
    doProfile = profile;
  }

  /**
   * It constructs a disjoint conditional constraint.
   *
   * @param origin1 variables specifying the origin in the first dimension.
   * @param origin2 variables specifying the origin in the second dimension.
   * @param length1 variables specifying the length in the first dimension.
   * @param length2 variables specifying the length in the second dimension.
   * @param exceptionIndices it specifies a list of pairs, where each pair specifies two rectangles
   *     which conditionally overlap.
   * @param exceptionCondition a variable specifying if a corresponding pair is nonoverlapping.
   */
  public DisjointConditional(
      IntVar[] origin1,
      IntVar[] origin2,
      IntVar[] length1,
      IntVar[] length2,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition) {

    checkInputForNullness(
        new String[] {
          "origin1", "origin2", "length1", "length2", "exceptionIndices", "exceptionCondition"
        },
        origin1,
        origin2,
        length1,
        length2,
        new Object[] {exceptionIndices},
        new Object[] {exceptionCondition});

    this.queueIndex = 2;

    int size = origin1.length;
    if (size == origin2.length && size == length1.length && size == length2.length) {

      this.rectangles = new Rectangle[size];
      for (int i = 0; i < size; i++) {
        this.rectangles[i] =
            new Rectangle(new IntVar[] {origin1[i], origin2[i], length1[i], length2[i]});
      }

    } else {
      throw new IllegalArgumentException(
          "DisjointConditional does not have equal sizes of length and origin vectors.");
    }

    addExceptions(exceptionIndices, exceptionCondition);

    this.numberId = idNumber.incrementAndGet();

    setScope(Stream.concat(Rectangle.getStream(this.rectangles), exceptionCondition.stream()));
  }

  /**
   * It constructs a disjoint conditional constraint.
   *
   * @param o1 variables specifying the origin in the first dimension.
   * @param o2 variables specifying the origin in the second dimension.
   * @param l1 variables specifying the length in the first dimension.
   * @param l2 variables specifying the length in the second dimension.
   * @param exceptionIndices list of rectangles that may not be considered
   * @param exceptionCondition conditions for rectangles that may not be considered
   * @param profile it specifies if the profiles are being used and computed within that constraint.
   */
  public DisjointConditional(
      IntVar[] o1,
      IntVar[] o2,
      IntVar[] l1,
      IntVar[] l2,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition,
      boolean profile) {
    this(o1, o2, l1, l2, exceptionIndices, exceptionCondition);
    doProfile = profile;
  }

  /**
   * It creates Disjoint conditional constraint.
   *
   * @param rectangles the rectangles within a constraint.
   * @param exceptionIndices list of rectangles that may not be considered
   * @param exceptionCondition conditions for rectangles that may not be considered
   */
  public DisjointConditional(
      IntVar[][] rectangles,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition) {

    if (rectangles == null) {
      throw new IllegalArgumentException("Rectangles list is null");
    }

    queueIndex = 2;
    IntVar[] rectVars;

    int size = rectangles[0].length;
    this.rectangles = new Rectangle[rectangles.length];

    for (int i = 0; i < rectangles.length; i++) {
      if (rectangles[i] == null) {
        throw new IllegalArgumentException(i + "-th list within rectangles list is null");
      }
      rectVars = rectangles[i];
      if (rectVars.length == size) {
        Rectangle rect = new Rectangle(rectVars);
        this.rectangles[i] = rect;
      } else {
        String s = "\nNot equal sizes of rectangle vectors in DisjointConditional";
        throw new IllegalArgumentException(s);
      }
    }
    if (size / 2 != 2) {
      String s = "\nRectangles of size > 2 not currently supported by DisjointConditional";
      throw new IllegalArgumentException(s);
    }

    addExceptions(exceptionIndices, exceptionCondition);

    numberId = idNumber.incrementAndGet();

    setScope(Stream.concat(Rectangle.getStream(this.rectangles), exceptionCondition.stream()));
  }

  /**
   * It creates Disjoint conditional constraint.
   *
   * @param rectangles the rectangles within a constraint.
   * @param exceptionIndices list of rectangles that may not be considered
   * @param exceptionCondition conditions for rectangles that may not be considered
   * @param profile it specifies if the profiles are being computed and used within that constraint.
   */
  public DisjointConditional(
      IntVar[][] rectangles,
      List<List<Integer>> exceptionIndices,
      List<? extends IntVar> exceptionCondition,
      boolean profile) {

    this(rectangles, exceptionIndices, exceptionCondition);
    doProfile = profile;
  }

  boolean checkRect(RectangleWithCondition r) {
    return r.condition() == null || (r.condition().min() == 1);
  }

  boolean conditionChanged(Set<IntVar> fdvQueue, int j) {
    boolean changed = false;
    List<IntVar> el = condVariables[j];
    int i = 0;
    while (!changed && i < el.size()) {
      changed = fdvQueue.contains(el.get(i));
      i++;
    }
    return changed;
  }

  boolean doesNotFit(int j, Rectangle r, Profile barrier) {
    IntDomain rOriginJdom = r.origin[j].dom();
    IntDomain rLengthJdom = r.length[j].dom();
    int minJ = rOriginJdom.min();
    int maxJ = rOriginJdom.max() + rLengthJdom.min();
    int durJ = rLengthJdom.min();
    return checkBarrierFit(barrier, minJ, maxJ, durJ);
  }

  int findMaxLength(int i, int length, Rectangle r) {

    int maxLength = length;
    IntDomain origin = r.origin[i].dom();
    int dur = r.length[i].min();

    for (int m = 0; m < origin.noIntervals(); m++) {
      int intervalLength = long2int((long) origin.rightElement(m) - origin.leftElement(m) + dur);
      if (maxLength < intervalLength) {
        maxLength = intervalLength;
      }
    }
    return maxLength;
  }

  boolean findRectangles(
      Rectangle r,
      int index,
      List<IntRectangle> usedRect,
      List<RectangleWithCondition> profileCandidates,
      List<RectangleWithCondition> overlappingRects,
      Set<IntVar> fdvQueue) {
    // Variable condition;
    boolean contains = false;
    boolean checkArea = false;

    long area = 0;
    int totalNumberOfRectangles = 0;
    int dim = r.dim();
    int[] startMin = new int[dim];
    int[] stopMax = new int[dim];
    int[] minLength = new int[dim];
    int[] rMin = new int[dim];
    int[] rMax = new int[dim];
    for (int i = 0; i < startMin.length; i++) {
      IntDomain rLengthDom = r.length[i].dom();
      startMin[i] = Integer.MAX_VALUE;
      stopMax[i] = Integer.MIN_VALUE;
      minLength[i] = rLengthDom.min();

      IntDomain rOriginDom = r.origin[i].dom();
      rMin[i] = rOriginDom.min();
      rMax[i] = rOriginDom.max() + rLengthDom.max();
    }

    for (RectangleWithCondition s : ((DisjointCondVarValue) evalRects[index].value()).rects) {
      FindRectanglesResult one = processOneRectangleForFind(s, dim, rMin, rMax, fdvQueue);
      if (one.overlap) {
        if (s.condition() == null || s.condition().max() != 0) {
          overlappingRects.add(s);
        }
        if (checkRect(s)) {
          if (one.use) {
            usedRect.add(one.useRect);
            contains = contains || one.schanged;
          }
          if (!one.minLength0 && one.j > 0) {
            profileCandidates.add(s);
            contains = contains || one.schanged;
          }
          if (!exclusionList.onList(s.index)) {
            checkArea = true;
            totalNumberOfRectangles++;
            mergeRectangleBounds(
                dim, one.soriginMin, one.soriginMax, one.slengthMin, startMin, stopMax, minLength);
            area += one.sareaValue;
          }
        }
      }
    }

    if (checkArea) {
      checkAreaFeasibility(r, startMin, stopMax, minLength, area, totalNumberOfRectangles);
    }

    return contains;
  }

  private FindRectanglesResult processOneRectangleForFind(
      RectangleWithCondition s, int dim, int[] rminBounds, int[] rmaxBounds, Set<IntVar> fdvQueue) {
    boolean overlap = true;
    boolean schanged = containsChangedVariable(s, fdvQueue) || conditionChanged(fdvQueue, s.index);
    IntRectangle useRect = new IntRectangle(dim);
    long sareaValue = 1;
    boolean use = true;
    boolean minLength0 = false;
    int j = 0;
    int[] soriginMin = new int[dim];
    int[] soriginMax = new int[dim];
    int[] slengthMin = new int[dim];

    for (int m = 0; m < dim && overlap; m++) {
      IntDomain sOriginIdom = s.origin[m].dom();
      IntDomain sLengthIdom = s.length[m].dom();
      final int sLengthiMin = sLengthIdom.min();
      int sOriginiMax = sOriginIdom.max();
      int sMin = sOriginIdom.min();
      int sMax = sOriginiMax + sLengthIdom.max();
      overlap = intervalOverlap(rminBounds[m], rmaxBounds[m], sMin, sMax);

      soriginMin[m] = sMin;
      soriginMax[m] = sOriginiMax + sLengthiMin;
      slengthMin[m] = sLengthiMin;

      int start = sOriginiMax;
      int stop = sMin + sLengthiMin;
      if (start <= stop) {
        useRect.add(start, stop - start);
        j++;
      } else {
        use = false;
      }
      minLength0 = minLength0 || (slengthMin[m] <= 0);
      sareaValue *= slengthMin[m];
    }
    return new FindRectanglesResult(
        overlap,
        use,
        useRect,
        schanged,
        minLength0,
        j,
        soriginMin,
        soriginMax,
        slengthMin,
        sareaValue);
  }

  private void mergeRectangleBounds(
      int dim,
      int[] soriginMin,
      int[] soriginMax,
      int[] slengthMin,
      int[] startMin,
      int[] stopMax,
      int[] minLength) {
    for (int i = 0; i < dim; i++) {
      if (soriginMin[i] < startMin[i]) {
        startMin[i] = soriginMin[i];
      }
      if (soriginMax[i] > stopMax[i]) {
        stopMax[i] = soriginMax[i];
      }
      if (minLength[i] > slengthMin[i]) {
        minLength[i] = slengthMin[i];
      }
    }
  }

  private void checkAreaFeasibility(
      Rectangle r,
      int[] startMin,
      int[] stopMax,
      int[] minLength,
      long area,
      int totalNumberOfRectangles) {
    area += r.minArea();
    long availArea = 1;
    long rectNumber = 1;
    for (int i = 0; i < startMin.length; i++) {
      IntDomain rOriginIdom = r.origin[i].dom();
      IntDomain rLengthIdom = r.length[i].dom();
      int rOriginiMin = rOriginIdom.min();
      int rOriginiMax = rOriginIdom.max();
      int rLengthiMin = rLengthIdom.min();
      if (rOriginiMin < startMin[i]) {
        startMin[i] = rOriginiMin;
      }
      if (rOriginiMax + rLengthiMin > stopMax[i]) {
        stopMax[i] = rOriginiMax + rLengthiMin;
      }
    }
    boolean minEqZero = false;
    for (int i = 0; i < startMin.length; i++) {
      // in long: the rectangles can lie more than Integer.MAX_VALUE apart
      long side = (long) stopMax[i] - startMin[i];
      availArea = area(availArea, side);
      if (minLength[i] == 0) {
        minEqZero = true;
      } else {
        rectNumber = area(rectNumber, side / minLength[i]);
      }
    }
    if (minEqZero) {
      rectNumber = Long.MAX_VALUE;
    }
    if (availArea < area || rectNumber < (totalNumberOfRectangles + 1)) {
      throw Store.failException;
    }
  }

  private static final class FindRectanglesResult {
    final boolean overlap;
    final boolean use;
    final IntRectangle useRect;
    final boolean schanged;
    final boolean minLength0;
    final int j;
    final int[] soriginMin;
    final int[] soriginMax;
    final int[] slengthMin;
    final long sareaValue;

    FindRectanglesResult(
        boolean overlap,
        boolean use,
        IntRectangle useRect,
        boolean schanged,
        boolean minLength0,
        int j,
        int[] soriginMin,
        int[] soriginMax,
        int[] slengthMin,
        long sareaValue) {
      this.overlap = overlap;
      this.use = use;
      this.useRect = useRect;
      this.schanged = schanged;
      this.minLength0 = minLength0;
      this.j = j;
      this.soriginMin = soriginMin;
      this.soriginMax = soriginMax;
      this.slengthMin = slengthMin;
      this.sareaValue = sareaValue;
    }
  }

  private void addExceptions(
      List<List<Integer>> exceptionIndices, List<? extends IntVar> exceptionCondition) {
    if (exceptionIndices == null || exceptionCondition == null) {
      throw new IllegalArgumentException(
          "DisjointConditional: exceptionIndices and exceptionCondition must not be null");
    }
    if (exceptionIndices.size() != exceptionCondition.size()) {
      throw new IllegalArgumentException(
          "DisjointConditional has "
              + exceptionIndices.size()
              + " exception pairs and "
              + exceptionCondition.size()
              + " exception conditions");
    }
    for (int i = 0; i < exceptionIndices.size(); i++) {
      List<Integer> pair = exceptionIndices.get(i);
      if (pair == null || pair.size() != 2 || pair.get(0) == null || pair.get(1) == null) {
        throw new IllegalArgumentException(
            "DisjointConditional: exception " + i + " is not a pair of rectangle indices");
      }
      exclusionList.add(new ExclusiveItem(pair.get(0), pair.get(1), exceptionCondition.get(i)));
    }
  }

  @SuppressWarnings("unchecked")
  @Override
  public void impose(Store store) {

    for (ExclusiveItem ei : exclusionList) {
      if (ei.i1() < 1
          || ei.i1() > rectangles.length
          || ei.i2() < 1
          || ei.i2() > rectangles.length
          || ei.i1() == ei.i2()) {
        throw new IllegalArgumentException(
            "DisjointConditional: exception "
                + ei
                + " must name two different rectangles numbered from 1 to "
                + rectangles.length);
      }
      if (ei.cond() == null || ei.cond().min() < 0 || ei.cond().max() > 1) {
        throw new IllegalArgumentException(
            "DisjointConditional: condition of exception " + ei + " must be a 0/1 variable");
      }
    }

    super.impose(store);

    condVariables = new ArrayList[rectangles.length + 1];

    evalRects = new DisjointCondVar[rectangles.length];
    for (int i = 0; i < rectangles.length; i++) {
      condVariables[i + 1] = exclusionList.fdvs(i + 1);

      List<RectangleWithCondition> rectsC = new ArrayList<>();
      for (int j = 0; j < rectangles.length; j++) {
        if (i != j) {
          IntVar c = exclusionList.condition(i, j);
          rectsC.add(new RectangleWithCondition(j + 1, rectangles[j], c));
        }
      }
      evalRects[i] = new DisjointCondVar(store, rectsC);
    }

    for (ExclusiveItem ei : exclusionList) {
      IntVar v = ei.cond();
      if (!v.singleton()) {
        queueVariable(store.level, v);
      }
    }
  }

  @Override
  public void consistency(Store store) {
    super.consistency(store);
    // a pair whose compulsory parts overlap in every dimension cannot be kept apart
    for (ExclusiveItem ei : exclusionList) {
      IntVar cond = ei.cond();
      if (cond.min() == 0 && cond.max() > 0) {
        Rectangle a = rectangles[ei.i1() - 1];
        Rectangle b = rectangles[ei.i2() - 1];
        boolean overlap = true;
        for (int d = 0; overlap && d < a.dim(); d++) {
          int start = Math.max(a.origin[d].max(), b.origin[d].max());
          int end =
              Math.min(
                  a.origin[d].min() + a.length[d].min(), b.origin[d].min() + b.length[d].min());
          overlap = start < end;
        }
        if (overlap) {
          cond.domain.inMax(store.level, cond, 0);
        }
      }
    }
    // the forbidden regions come from the lengths of the other rectangles, so a rectangle with a
    // side of length 0 strictly inside another forbids nothing: check settled pairs as Disjoint
    // does
    for (int i = 0; i < rectangles.length; i++) {
      if (rectangles[i].settled()) {
        for (int j = i + 1; j < rectangles.length; j++) {
          if (rectangles[j].settled() && Disjoint.groundOverlap(rectangles[i], rectangles[j])) {
            IntVar cond = exclusionList.condition(i, j);
            if (cond == null) {
              throw Store.failException;
            }
            cond.domain.inMax(store.level, cond, 0);
          }
        }
      }
    }
  }

  Interval minForbiddenInterval(
      int start, int i, Rectangle r, List<IntRectangle> consideredRect, int minI) {

    if (notFit(i, r, consideredRect)) {
      return new Interval(start, minI);
    } else {
      // nothing forbidden; a sentinel interval could be a real one ending at -1
      return null;
    }
  }

  void narrowIthCondition(
      int i,
      Rectangle r,
      List<IntRectangle> usedRect,
      List<RectangleWithCondition> profileCandidates) {
    int j = i == 0 ? 1 : 0;
    int rSize = long2int((long) r.origin[j].max() - r.origin[j].min());
    int rLengthjMin = r.length[j].min();

    if (!profileCandidates.isEmpty() && doProfile) {
      profileNarrowingCondition(i, r, profileCandidates);
    }

    if (!usedRect.isEmpty()) {

      IntRectangle[] usedRectArray = new IntRectangle[usedRect.size()];

      usedRectArray = usedRect.toArray(usedRectArray);

      TreeSet<IntRectangle> starts = new TreeSet<>(dimIthMinComparator.apply(i));
      Collections.addAll(starts, usedRectArray);

      IntRectangle strtR = new IntRectangle(r.dim);
      IntRectangle maxRect = new IntRectangle(r.dim);
      for (int k = 0; k < r.dim; k++) {
        IntDomain rOrigin = r.origin[k].dom();
        IntDomain rLength = r.length[k].dom();
        strtR.add(rOrigin.min(), rLength.min());
        if (k == i) {
          maxRect.add(rOrigin.max(), rLength.max());
        } else {
          maxRect.add(rOrigin.min(), rLength.min());
        }
      }
      starts.add(strtR);

      List<IntRectangle> consideredRect = new ArrayList<>();
      for (IntRectangle ir : starts) {
        narrowOriginForStart(
            ir.origins[i], i, j, r, usedRectArray, consideredRect, rSize, rLengthjMin);
      }

      narrowLengthWithBarrier(i, j, r, usedRectArray, maxRect, rSize, rLengthjMin);
    }
  }

  private void narrowOriginForStart(
      int s,
      int i,
      int j,
      Rectangle r,
      IntRectangle[] usedRectArray,
      List<IntRectangle> consideredRect,
      int rsizeValue,
      int rlengthjMin) {
    consideredRect.clear();
    int minI = Integer.MAX_VALUE;
    long rectSize = 0;
    for (IntRectangle t : usedRectArray) {
      int tempMin = t.origins[i] + t.lengths[i];
      // the forbidden origins found below reach down to s - length(r) + 1, so only rectangles
      // that start at or before s overlap r at all of them
      if (t.origins[i] <= s && s < tempMin) {
        consideredRect.add(t);
        rectSize += t.lengths[j];
        if (tempMin < minI) {
          minI = tempMin;
        }
      }
    }
    if (consideredRect.isEmpty()
        || rsizeValue >= (rectSize + (long) (rlengthjMin - 1) * consideredRect.size())) {
      return;
    }
    IntDomain rOriginDom = r.origin[i].dom();
    for (int m = 0; m < rOriginDom.noIntervals(); m++) {
      if (s < rOriginDom.leftElement(m) || s > rOriginDom.rightElement(m)) {
        continue;
      }
      Interval exclude = minForbiddenInterval(s, i, r, consideredRect, minI);
      if (exclude == null) {
        continue;
      }
      // removes the origins strictly between min and exclude.max(), which may lie beyond
      // MIN_INT..MAX_INT or wrap in int
      long min = (long) exclude.min() - r.length[i].min();
      if (min + 1 >= exclude.max()) {
        continue;
      }
      if (traceNarrOn) {
        log.debug(
            "7. Obligatory rectangles Narrow {}\n{}\n{} out of ({}, {}) length={}",
            consideredRect,
            r,
            r.origin[i],
            min,
            exclude.max(),
            r.length[i].min());
      }
      removeBetween(currentStore, r.origin[i], min, exclude.max());
    }
  }

  private void narrowLengthWithBarrier(
      int i,
      int j,
      Rectangle r,
      IntRectangle[] usedRectArray,
      IntRectangle maxRect,
      int rsizeValue,
      int rlengthjMin) {
    List<IntRectangle> consideredRectDur = new ArrayList<>();
    long barierSize = 0;
    for (IntRectangle t : usedRectArray) {
      if (t.overlap(maxRect)) {
        consideredRectDur.add(t);
        barierSize += t.lengths[j];
      }
    }
    if (consideredRectDur.isEmpty()
        || rsizeValue >= (barierSize + (rlengthjMin - 1) * consideredRectDur.size())) {
      return;
    }
    IntRectangle[] rects = consideredRectDur.toArray(IntRectangle[]::new);
    Arrays.sort(rects, dimIthMinComparator.apply(i));
    Profile barrier = new Profile();
    int newMaxLength = 0;
    boolean lengthOk = true;
    for (IntRectangle hinder : rects) {
      barrier.addToProfile(hinder.origins[j], hinder.origins[j] + hinder.lengths[j], 1);
      if (doesNotFit(j, r, barrier)) {
        lengthOk = false;
        newMaxLength = long2int((long) hinder.origins[i] - r.origin[i].min());
        break;
      }
    }
    if (lengthOk) {
      return;
    }
    int maxLength = findMaxLength(i, newMaxLength, r);
    if (maxLength >= r.length[i].max()) {
      return;
    }
    if (traceNarrOn) {
      log.debug(
          "9. Obligatory rectangles Narrow {} in {}..{}",
          r.length[i],
          IntDomain.MIN_INT,
          maxLength);
    }
    r.length[i].domain.inMax(currentStore.level, r.length[i], maxLength);
  }

  void narrowRectangleCondition(
      Rectangle r, List<IntRectangle> usedRect, List<RectangleWithCondition> profileCandidates) {

    if (traceOn) {
      log.debug("Narrowing {}", r);
      log.debug("{}", profileCandidates);
    }

    for (int i = 0; i < r.dim; i++) {
      // narrow in i-th dimension
      narrowIthCondition(i, r, usedRect, profileCandidates);
    }
  }

  @Override
  void narrowRectangles(Set<IntVar> fdvQueue) {
    Rectangle r;
    boolean needToNarrow = false;

    for (int l = 0; l < rectangles.length; l++) {
      r = rectangles[l];

      boolean minLengthLt0 = false;
      for (int i = 0; i < r.dim(); i++) {
        minLengthLt0 = minLengthLt0 || (r.length[i].min() < 0);
      }

      if (!minLengthLt0 // Check for rectangle r which has
      // all lengths > 0
      ) {
        // and are not fixed already

        needToNarrow = needToNarrow || containsChangedVariable(r, fdvQueue);

        List<IntRectangle> usedRect = new ArrayList<>();
        List<RectangleWithCondition> profileCandidates = new ArrayList<>();
        List<RectangleWithCondition> overlappingRects = new ArrayList<>();
        boolean ntN = findRectangles(r, l, usedRect, profileCandidates, overlappingRects, fdvQueue);

        needToNarrow = needToNarrow || ntN || conditionChanged(fdvQueue, l + 1);

        if (needToNarrow) {

          if (overlappingRects.size()
              != ((DisjointCondVarValue) evalRects[l].value()).rects.length) {
            DisjointCondVarValue newRects = new DisjointCondVarValue();
            newRects.setValue(overlappingRects);
            evalRects[l].update(newRects);
          }

          // Checking r against all s with minUse in the domain of r
          narrowRectangleCondition(r, usedRect, profileCandidates);
        }
      }
    }
  }

  boolean notFit(int i, Rectangle r, List<IntRectangle> consideredRect) {
    boolean excludedState = true;
    Profile barrier = new Profile();

    int j = 0;
    while (excludedState && j < r.dim) {
      if (i != j) {
        IntDomain rOriginJdom = r.origin[j].dom();
        IntDomain rLengthJdom = r.length[j].dom();
        int minJ = rOriginJdom.min();
        final int maxJ = rOriginJdom.max() + rLengthJdom.min();
        int durJ = rLengthJdom.min();

        barrier.clear();
        for (IntRectangle hinder : consideredRect) {
          int hinderJ = hinder.origins[j];
          barrier.addToProfile(hinderJ, hinderJ + hinder.lengths[j], 1);
        }

        excludedState =
            durJ == 0
                ? !pointFits(consideredRect, j, minJ, maxJ)
                : checkBarrierFit(barrier, minJ, maxJ, durJ);
      }
      j++;
    }
    return excludedState;
  }

  void profileCheckInterval(
      Store store,
      DisjointConditionalProfile profile,
      int limit,
      IntVar start,
      IntVar duration,
      int minVal,
      int maxVal,
      IntVar resources) {
    int dur = duration.min();
    int intervalEnd = maxVal + dur;
    for (ProfileItem p : profile) {
      if (traceOn) {
        log.debug("Comparing [{} {}] with profile item {}", minVal, maxVal, p);
      }
      if (intervalOverlap(minVal, intervalEnd, p.min, p.max)) {
        applyDisjointProfilePruning(store, profile, limit, start, duration, p, dur, resources);
      }
    }
  }

  private void applyDisjointProfilePruning(
      Store store,
      DisjointConditionalProfile profile,
      int limit,
      IntVar start,
      IntVar duration,
      ProfileItem p,
      int dur,
      IntVar resources) {
    IntDomain startDom = start.dom();
    if (needsStartNarrowing(p, limit, resources, dur, startDom)) {
      if (traceNarrOn) {
        log.debug(
            "6. Profile Narrowed {} \\ ({}, {}); duration={}; resources={}, limit={}\n{}",
            start,
            (long) p.min - dur,
            p.max,
            duration,
            resources,
            limit,
            profile);
      }
      removeBetween(store, start, (long) p.min - dur, p.max);
    } else if (needsResourcesNarrowing(p, limit, resources, dur, startDom)) {
      narrowResourcesDomain(store, resources, p, limit, "8. Profile Narrowed {} in {} => {}");
    }
  }

  void profileCheckRectangle(DisjointConditionalProfile profile, Rectangle r, int i, int j) {

    IntVar s = r.origin[i];
    IntVar dur = r.length[i];
    IntVar resUse = r.length[j];
    IntDomain rOriginJdom = r.origin[j].dom();
    int limit = long2int((long) rOriginJdom.max() + resUse.max() - rOriginJdom.min());

    if (traceOn) {
      log.debug("Start time = {}, resource use = {}", s, resUse);
    }

    IntDomain d = s.dom();
    for (int m = 0; m < d.noIntervals(); m++) {
      profileCheckInterval(
          currentStore, profile, limit, s, dur, d.leftElement(m), d.rightElement(m), resUse);
    }
  }

  void profileNarrowingCondition(
      int i, Rectangle r, List<RectangleWithCondition> profileCandidates) {
    // check profile first

    DisjointConditionalProfile profile = new DisjointConditionalProfile();

    for (int j = 0; j < r.dim; j++) {
      if (j != i && r.length[i].min() != 0) {

        profile.make(j, i, r, profileCandidates, exclusionList);

        if (!profile.isEmpty()) {
          if (traceOn) {
            log.debug(" *** {}\n{}", r, profileCandidates);
            log.debug("Profile in dimension {} and {}\n{}", i, j, profile);
          }

          profileCheckRectangle(profile, r, i, j);
        }
      }
    }
  }

  @Override
  public boolean satisfied() {
    boolean sat = true;

    Rectangle recti;
    Rectangle rectj;
    int i = 0;
    while (sat && i < rectangles.length) {
      recti = rectangles[i];
      int j = 0;
      Rectangle[] toEvaluate = ((DisjointCondVarValue) evalRects[i].value()).rects;
      while (sat && j < toEvaluate.length) {
        rectj = toEvaluate[j];
        sat = !recti.domOverlap(rectj);
        j++;
      }
      i++;
    }
    return sat;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : disjointConditional( ");

    int i = 0;
    for (Rectangle rectangle : rectangles) {
      result.append(rectangle);
      if (i < rectangles.length - 1) {
        result.append(", ");
      }
      i++;
    }

    result.append(", ").append(exclusionList).append(")");

    return result.toString();
  }
}
