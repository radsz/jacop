/*
 * AbstractDiff.java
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
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.IntFunction;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.Stateful;
import org.jacop.api.UsesQueueVariable;
import org.jacop.constraints.diffn.SameOrigin;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * The propagation shared by the two-dimensional rectangle constraints Diff2, Disjoint and
 * DisjointConditional: forbidden regions, area checks, profiles and pruning of the lengths.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
abstract class AbstractDiff extends Constraint
    implements UsesQueueVariable, Stateful, SatisfiedPresent {

  protected static final boolean TRACE = false;
  protected static boolean traceOn = TRACE;
  private static final boolean TRACE_NARR = false;
  private static boolean traceNarrOn = TRACE_NARR;
  protected final IntFunction<Comparator<IntRectangle>> dimIthMinComparator =
      dim ->
          (IntRectangle o1, IntRectangle o2) -> {
            return Integer.compare(o1.origins[dim], o2.origins[dim]);
          };

  /** It specifies the list of rectangles which are of interest for this diff constraint. */
  protected Rectangle[] rectangles;

  Store currentStore;
  Set<IntVar> variableQueue = new HashSet<>();

  /** It specifies if the constraint should compute and use the profile. */
  boolean doProfile = true;

  // the rectangles that share their origin variables and the lengths of all rectangles; null when
  // no origin vector repeats or the rule does not hold
  private int[][] sameOrigin;
  private IntVar[][] sameOriginLengths;

  private int minPosition;
  // use to collect information on possible length of rectangles for pruning
  private List<Integer> durMax;

  // the least start of the segment of starts that the last entry of durMax bounds
  private int segmentStart;

  /** It constructs the shared part of a rectangle constraint. */
  protected AbstractDiff() {}

  /**
   * It checks that the rectangles have no null variables and no negative lengths, which the
   * propagation does not handle, and imposes the constraint.
   *
   * @param store the constraint store in which the constraint is imposed.
   */
  @Override
  public void impose(Store store) {
    for (int i = 0; i < rectangles.length; i++) {
      Rectangle r = rectangles[i];
      for (int d = 0; d < r.dim; d++) {
        if (r.origin[d] == null || r.length[d] == null) {
          throw new IllegalArgumentException(
              getClass().getSimpleName() + ": rectangle " + i + " has a null variable");
        }
        if (r.length[d].min() < 0) {
          throw new IllegalArgumentException(
              getClass().getSimpleName()
                  + ": rectangle "
                  + i
                  + " has length "
                  + r.length[d]
                  + " that can be negative");
        }
        // the rules compute the end of a rectangle as an int
        Math.addExact(r.origin[d].max(), r.length[d].max());
      }
    }
    super.impose(store);
    if (sameOriginRule()) {
      IntVar[][] origins = new IntVar[rectangles.length][];
      IntVar[][] lengths = new IntVar[rectangles.length][];
      for (int i = 0; i < rectangles.length; i++) {
        origins[i] = rectangles[i].origin;
        lengths[i] = rectangles[i].length;
      }
      sameOrigin = SameOrigin.groups(origins);
      sameOriginLengths = lengths;
    }
  }

  /**
   * Tells whether every two rectangles must not overlap, so that two rectangles with the same
   * origin variables do not both have positive lengths (see {@link SameOrigin}).
   *
   * @return true when the rule on rectangles sharing their origin variables holds.
   */
  boolean sameOriginRule() {
    return false;
  }

  @Override
  public void removeLevel(int level) {
    variableQueue.clear();
  }

  @Override
  public void consistency(Store store) {

    currentStore = store;

    do {

      store.propagationHasOccurred = false;

      if (sameOrigin != null) {
        // the forbidden regions read the origins' bounds and see no overlap of two rectangles at
        // one wide origin
        SameOrigin.prune(store, sameOrigin, sameOriginLengths);
      }

      Set<IntVar> fdvs = variableQueue;
      variableQueue = new HashSet<>();
      narrowRectangles(fdvs);

    } while (store.propagationHasOccurred);
  }

  boolean containsChangedVariable(Rectangle r, Set<IntVar> fdvQueue) {
    boolean contains = false;
    int dim = r.dim;
    int i = 0;
    while (!contains && i < dim) {
      contains = fdvQueue.contains(r.origin[i]) || fdvQueue.contains(r.length[i]);
      i++;
    }
    return contains;
  }

  boolean intervalOverlap(int min1, int max1, int min2, int max2) {
    return min1 < max2 && max1 > min2;
  }

  /**
   * Helper method to check if a rectangle fits around barriers in a given dimension.
   *
   * @param barrier the profile barrier
   * @param minJ minimum position in dimension j
   * @param maxJ maximum position in dimension j
   * @param durJ duration in dimension j
   * @return true if the rectangle does not fit (excluded state)
   */
  protected boolean checkBarrierFit(Profile barrier, int minJ, int maxJ, int durJ) {
    boolean excludedState = true;
    int currentJposition = minJ;
    int k = 0;
    int barrierSize = barrier.size();
    while (k < barrierSize && excludedState) {
      ProfileItem p = barrier.get(k);
      int hinderStart = p.min;
      int hinderStop = p.max;
      if ((long) hinderStart - currentJposition >= durJ) {
        excludedState = false;
      }
      currentJposition = hinderStop;
      k++;
    }
    if (excludedState && (long) maxJ - currentJposition >= durJ) {
      excludedState = false;
    }
    return excludedState;
  }

  private Pair minForbiddenInterval(
      int start, int i, Rectangle r, List<IntRectangle> consideredRect) {

    if (notFit(i, r, consideredRect, start)) {
      return new Pair(start, start + minPosition);
    } else {
      // nothing forbidden; a sentinel pair could be a real interval ending at -1
      return null;
    }
  }

  private void narrowIth(
      int i, Rectangle r, List<IntRectangle> usedRect, List<Rectangle> profileCandidates) {
    final int rLengthiMin = r.length[i].min();

    durMax = new ArrayList<>();
    durMax.add(Integer.MAX_VALUE);
    segmentStart = r.origin[i].min();

    if (!profileCandidates.isEmpty() && doProfile) {
      profileNarrowing(i, r, profileCandidates);
    }

    durMax = new ArrayList<>();
    durMax.add(Integer.MAX_VALUE);
    segmentStart = r.origin[i].min();

    if (usedRect.isEmpty()) {
      return;
    }

    IntRectangle[] usedRectArray = usedRect.toArray(IntRectangle[]::new);
    TreeSet<IntRectangle> starts = buildStartsForNarrowIth(i, r, usedRectArray);
    List<IntRectangle> consideredRect = new ArrayList<>();
    for (IntRectangle ir : starts) {
      int s = ir.origins[i];
      consideredRect.clear();
      for (IntRectangle t : usedRectArray) {
        int tCompletion = t.origins[i] + t.lengths[i];
        if (t.origins[i] <= s && (long) s - rLengthiMin < tCompletion) {
          consideredRect.add(t);
        }
      }
      if (!consideredRect.isEmpty()) {
        applyForbiddenIntervalIfInDomain(i, r, s, consideredRect);
      }
    }

    if (traceOn) {
      log.debug("10. length = {}", durMax);
    }
    int lengthLimit = 0;
    for (int l : durMax) {
      if (lengthLimit < l) {
        lengthLimit = l;
      }
    }
    if (traceNarrOn) {
      log.debug("10. Duration {} <-- 0..{}", r.length[i], lengthLimit);
    }
    r.length[i].domain.in(currentStore.level, r.length[i], 0, lengthLimit);
  }

  private TreeSet<IntRectangle> buildStartsForNarrowIth(
      int i, Rectangle r, IntRectangle[] usedRectArray) {
    TreeSet<IntRectangle> starts = new TreeSet<>(dimIthMinComparator.apply(i));
    Collections.addAll(starts, usedRectArray);
    int sizeOfstartsOfR =
        Math.max(r.origin[0].domain.noIntervals(), r.origin[1].domain.noIntervals());
    IntRectangle[] startsOfR = new IntRectangle[sizeOfstartsOfR];
    for (int k = 0; k < sizeOfstartsOfR; k++) {
      startsOfR[k] = new IntRectangle(r.dim);
    }
    for (int k = 0; k < r.dim; k++) {
      IntDomain rOrigin = r.origin[k].dom();
      int rOriginSize = rOrigin.noIntervals();
      for (int n = 0; n < sizeOfstartsOfR; n++) {
        if (n < rOriginSize) {
          startsOfR[n].add(rOrigin.leftElement(n), 0);
        } else {
          startsOfR[n].add(rOrigin.min(), 0);
        }
      }
    }
    Collections.addAll(starts, startsOfR);
    return starts;
  }

  private void applyForbiddenIntervalIfInDomain(
      int i, Rectangle r, int s, List<IntRectangle> consideredRect) {
    IntDomain rIdom = r.origin[i].dom();
    if (s < rIdom.min() || s > rIdom.max()) {
      return;
    }
    Pair exclude = minForbiddenInterval(s, i, r, consideredRect);
    if (exclude == null) {
      return;
    }
    if (traceNarrOn) {
      log.debug(
          "7. Obligatory rectangles Narrow {} in {} --> {}",
          r.origin[i],
          outside((long) exclude.min - r.length[i].min(), exclude.max),
          r.origin[i]);
    }
    removeBetween(currentStore, r.origin[i], (long) exclude.min - r.length[i].min(), exclude.max);
    computeNewMaxDuration(r.origin[i], exclude.min, exclude.max);
  }

  private void computeNewMaxDuration(IntVar start, int excludeMin, int excludeMax) {
    // a start of the current segment, before the excluded interval, leaves at most excludeMin -
    // start for the length, and the least start of the segment (not of the interval of the domain
    // that meets the exclusion, which a hole may separate from it) leaves the most
    if (segmentStart <= excludeMin && meets(start, excludeMin, excludeMax)) {
      int dMax = long2int((long) excludeMin - segmentStart);
      if (dMax < durMax.getLast()) {
        durMax.set(durMax.size() - 1, dMax);
      }
    }
    // the starts after the excluded interval begin a new segment, whose length is not limited yet;
    // the start domain may have a hole at excludeMax itself
    if (start.max() >= excludeMax) {
      durMax.add(Integer.MAX_VALUE);
      segmentStart = Math.max(segmentStart, start.dom().nextValue(excludeMax - 1));
    }
    if (traceOn) {
      log.debug("+++ {}", durMax);
    }
  }

  // the values up to below and from above on; a forbidden interval or a profile item can end one
  // past IntDomain.MAX_INT, and the values below it can end below IntDomain.MIN_INT: such parts
  // are left out
  static void removeBetween(Store store, IntVar v, long below, long above) {
    // removes the values strictly between below and above: a domain made of the values outside
    // would end at MIN_INT..MAX_INT, and v may hold values beyond them
    long lo = Math.max(below + 1, Integer.MIN_VALUE);
    long hi = Math.min(above - 1, Integer.MAX_VALUE);
    if (lo <= hi) {
      v.domain.inComplement(store.level, v, (int) lo, (int) hi);
    }
  }

  private static IntervalDomain outside(long below, long above) {
    IntervalDomain update = new IntervalDomain();
    if (below >= IntDomain.MIN_INT) {
      update.unionAdapt(IntDomain.MIN_INT, (int) Math.min(below, IntDomain.MAX_INT));
    }
    if (above <= IntDomain.MAX_INT) {
      update.unionAdapt((int) Math.max(above, IntDomain.MIN_INT), IntDomain.MAX_INT);
    }
    return update;
  }

  private static boolean meets(IntVar start, int excludeMin, int excludeMax) {
    for (IntervalEnumeration ie = start.dom().intervalEnumeration(); ie.hasMoreElements(); ) {
      Interval i = ie.nextElement();
      if (excludeMax >= i.min() && excludeMin <= i.max()) {
        return true;
      }
    }
    return false;
  }

  void narrowRectangle(
      Rectangle r, List<IntRectangle> usedRect, List<Rectangle> profileCandidates) {

    if (traceOn) {
      log.debug("Narrowing {}", r);
      log.debug("{}", usedRect);
    }

    for (int i = 0; i < r.dim; i++) {
      // narrow in i-th dimension
      narrowIth(i, r, usedRect, profileCandidates);
    }
  }

  abstract void narrowRectangles(Set<IntVar> fdvQueue);

  private boolean notFit(
      int i, Rectangle r, List<IntRectangle> consideredRect, int barierPosition) {
    int j = 0;
    boolean excludedState = true;
    while (excludedState && j < r.dim) {
      if (i != j) {
        excludedState = checkDimensionFits(i, j, r, consideredRect, barierPosition);
      }
      j++;
    }
    return excludedState;
  }

  private boolean checkDimensionFits(
      int i, int j, Rectangle r, List<IntRectangle> consideredRect, int barierPosition) {
    Profile barrier = new Profile((short) Profile.DIFFN);
    IntDomain rOriginJdom = r.origin[j].dom();
    IntDomain rLengthJdom = r.length[j].dom();
    int minJ = rOriginJdom.min();
    final int maxJ = rOriginJdom.max() + rLengthJdom.min();
    int durJ = rLengthJdom.min();

    for (IntRectangle hinder : consideredRect) {
      int hinderJ = hinder.origins[j];
      int hinderValue = hinder.origins[i] + hinder.lengths[i] - barierPosition;
      if (hinderValue > 0) {
        barrier.addToProfile(hinderJ, hinderJ + hinder.lengths[j], hinderValue);
      }
    }

    boolean excludedState =
        durJ == 0
            ? !pointFits(i, consideredRect, j, minJ, maxJ, barierPosition)
            : checkBarrierFit(barrier, minJ, maxJ, durJ);
    if (excludedState) {
      fillBarrierGapsAndSetMinPosition(barrier, minJ, maxJ, durJ, 0);
    }
    return excludedState;
  }

  /**
   * Checks whether a rectangle of zero length in dimension j fits between the hindering rectangles.
   * The merged barrier profile cannot tell: two touching rectangles leave no gap in it, yet a
   * segment may lie on their common border.
   */
  private static boolean pointFits(
      int i, List<IntRectangle> consideredRect, int j, int minJ, int maxJ, int barierPosition) {
    if (fitsAt(i, consideredRect, j, minJ, barierPosition)) {
      return true;
    }
    for (IntRectangle hinder : consideredRect) {
      int end = hinder.origins[j] + hinder.lengths[j];
      if (end > minJ && end <= maxJ && fitsAt(i, consideredRect, j, end, barierPosition)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Checks whether a rectangle of zero length in dimension j fits between the hindering rectangles,
   * when every one of them hinders (no barrier position in the other dimension).
   */
  static boolean pointFits(List<IntRectangle> hinders, int j, int minJ, int maxJ) {
    if (fitsAt(hinders, j, minJ)) {
      return true;
    }
    for (IntRectangle hinder : hinders) {
      int end = hinder.origins[j] + hinder.lengths[j];
      if (end > minJ && end <= maxJ && fitsAt(hinders, j, end)) {
        return true;
      }
    }
    return false;
  }

  private static boolean fitsAt(List<IntRectangle> hinders, int j, int x) {
    for (IntRectangle hinder : hinders) {
      int hinderJ = hinder.origins[j];
      if (hinderJ < x && x < hinderJ + hinder.lengths[j]) {
        return false;
      }
    }
    return true;
  }

  private static boolean fitsAt(
      int i, List<IntRectangle> consideredRect, int j, int x, int barierPosition) {
    for (IntRectangle hinder : consideredRect) {
      int hinderJ = hinder.origins[j];
      if (hinder.origins[i] + hinder.lengths[i] - barierPosition > 0
          && hinderJ < x
          && x < hinderJ + hinder.lengths[j]) {
        return false;
      }
    }
    return true;
  }

  private void fillBarrierGapsAndSetMinPosition(
      Profile barrier, int minJ, int maxJ, int durJ, int minimalAfter) {
    ProfileItem first = barrier.getFirst();
    ProfileItem last = barrier.getLast();
    if (minJ < first.min) {
      barrier.addToProfile(minJ, first.min, minimalAfter);
    }
    if (maxJ > last.max) {
      barrier.addToProfile(last.max, maxJ, minimalAfter);
    }
    List<Interval> toAdd = new ArrayList<>();
    for (int m = 0; m < barrier.size() - 1; m++) {
      ProfileItem p = barrier.get(m);
      ProfileItem pNext = barrier.get(m + 1);
      if (p.max != pNext.min) {
        toAdd.add(new Interval(p.max, pNext.min));
      }
    }
    for (Interval v : toAdd) {
      barrier.addToProfile(v.min(), v.max(), minimalAfter);
    }

    int minSizeAfterBarier = IntDomain.MAX_INT;
    for (ProfileItem p : barrier) {
      if (p.value < minSizeAfterBarier) {
        if (p.value == minimalAfter && (long) p.max - p.min >= durJ) {
          minSizeAfterBarier = minimalAfter;
          break;
        }
        if (p.value > minimalAfter) {
          minSizeAfterBarier = p.value;
        }
      }
    }
    minPosition = minSizeAfterBarier;
  }

  /**
   * Helper method to check if a profile item requires narrowing the start domain.
   *
   * @param p the profile item
   * @param limit the resource limit
   * @param resources the resource variable
   * @param dur the duration
   * @param startDom the start domain
   * @return true if start domain needs narrowing
   */
  protected boolean needsStartNarrowing(
      ProfileItem p, int limit, IntVar resources, int dur, IntDomain startDom) {
    return limit - p.value < resources.min()
        && (long) p.min - dur + 1 <= startDom.max()
        && p.max - 1 >= startDom.min();
  }

  /**
   * Helper method to check if a profile item requires narrowing the resources domain.
   *
   * @param p the profile item
   * @param limit the resource limit
   * @param resources the resource variable
   * @param dur the duration
   * @param startDom the start domain
   * @return true if resources domain needs narrowing
   */
  protected boolean needsResourcesNarrowing(
      ProfileItem p, int limit, IntVar resources, int dur, IntDomain startDom) {
    int startVal = startDom.max();
    int stop = startDom.min() + dur;
    return startVal < stop
        && intervalOverlap(startVal, stop, p.min, p.max)
        && limit - p.value < resources.max();
  }

  /**
   * Helper method to narrow start domain based on profile item.
   *
   * @param store the store
   * @param start the start variable
   * @param p the profile item
   * @param dur the duration
   * @param traceMessage the trace message format (may be null)
   */
  protected void narrowStartDomain(
      Store store, IntVar start, ProfileItem p, int dur, String traceMessage) {
    if (traceNarrOn && traceMessage != null) {
      log.debug(traceMessage, start, outside((long) p.min - dur, p.max), start);
    }

    removeBetween(store, start, (long) p.min - dur, p.max);
  }

  /**
   * Helper method to narrow resources domain based on profile item.
   *
   * @param store the store
   * @param resources the resources variable
   * @param p the profile item
   * @param limit the resource limit
   * @param traceMessage the trace message format (may be null)
   */
  protected void narrowResourcesDomain(
      Store store, IntVar resources, ProfileItem p, int limit, String traceMessage) {
    int updateMax = limit - p.value;
    IntervalDomain update = new IntervalDomain(0, updateMax);

    if (traceNarrOn && traceMessage != null) {
      log.debug(traceMessage, resources, update, resources);
    }

    resources.domain.in(store.level, resources, update);
  }

  private void profileCheckInterval(
      Store store,
      DiffnProfile profile,
      int limit,
      IntVar start,
      IntVar duration,
      int imin,
      int imax,
      IntVar resources) {
    int dur = duration.min();
    int intervalEnd = imax + dur;
    for (ProfileItem p : profile) {
      if (traceOn) {
        log.debug("Comparing [{}, {}] with profile item {}", imin, imax, p);
      }
      if (!intervalOverlap(imin, intervalEnd, p.min, p.max)) {
        continue;
      }
      applyProfilePruningForOverlap(store, limit, start, duration, p, dur, resources);
    }
  }

  private void applyProfilePruningForOverlap(
      Store store,
      int limit,
      IntVar start,
      IntVar duration,
      ProfileItem p,
      int dur,
      IntVar resources) {
    IntDomain startDom = start.dom();
    if (needsStartNarrowing(p, limit, resources, dur, startDom)) {
      applyStartNarrowing(store, start, duration, p);
    } else if (needsResourcesNarrowing(p, limit, resources, dur, startDom)) {
      narrowResourcesDomain(store, resources, p, limit, "8. Profile Narrowed {} in {} => {}");
    }
  }

  private void applyStartNarrowing(Store store, IntVar start, IntVar duration, ProfileItem p) {
    narrowStartDomain(store, start, p, duration.min(), "6. Profile Narrowed {} \\ {} => {}");
    computeNewMaxDuration(start, p.min, p.max);
    int lengthLimit = 0;
    for (int l : durMax) {
      if (lengthLimit < l) {
        lengthLimit = l;
      }
    }
    if (traceNarrOn) {
      log.debug("6b. Length {} <-- 0..{}", duration, lengthLimit);
    }
    duration.domain.in(currentStore.level, duration, 0, lengthLimit);
  }

  void profileCheckRectangle(DiffnProfile profile, Rectangle r, int i, int j) {

    IntVar s = r.origin[i];
    IntVar dur = r.length[i];
    IntVar resUse = r.length[j];
    IntDomain rOriginJdom = r.origin[j].dom();
    int limit = long2int((long) rOriginJdom.max() + resUse.max() - rOriginJdom.min());

    if (traceOn) {
      log.debug("Start time = {}, resource use = {}", s, resUse);
    }

    IntDomain sDom = s.dom();

    for (int m = 0; m < sDom.noIntervals(); m++) {
      profileCheckInterval(
          currentStore, profile, limit, s, dur, sDom.leftElement(m), sDom.rightElement(m), resUse);
    }
  }

  void profileNarrowing(int i, Rectangle r, List<Rectangle> profileCandidates) {
    // check profile first

    DiffnProfile profile = new DiffnProfile();

    for (int j = 0; j < r.dim; j++) {
      if (j != i) {
        profile.make(j, i, r, profileCandidates);

        if (!profile.isEmpty()) {
          if (traceOn) {
            log.debug("{}\n{}", r, profileCandidates);
            log.debug("Profile in dimension {} and {}\n{}", i, j, profile);
          }

          profileCheckRectangle(profile, r, i, j);
        }
      }
    }
  }

  @Override
  public void queueVariable(int level, Var v) {
    // the variables queued at a lower level are kept: when the constraint was imposed or a
    // variable changed without a consistency before the level was raised, they are still to check
    // (a consistency takes the queue, and removing a level clears it)
    variableQueue.add((IntVar) v);
  }

  /**
   * Checks satisfaction using evalRects (backtrackable rectangle sets), for Diff2 and Disjoint.
   *
   * @param evalRects the backtrackable rectangle variables.
   * @return true if no evaluated rectangle pairs overlap.
   */
  protected boolean satisfiedEval(Diff2Var[] evalRects) {
    boolean sat = true;
    int i = 0;
    while (sat && i < rectangles.length) {
      Rectangle recti = rectangles[i];
      Rectangle[] toEvaluate = ((Diff2VarValue) evalRects[i].value()).rects;
      int j = 0;
      while (sat && j < toEvaluate.length) {
        sat = !recti.domOverlap(toEvaluate[j]);
        j++;
      }
      i++;
    }
    return sat;
  }

  /**
   * Shared narrowRectangles implementation for subclasses that use evalRects (Diff2 and Disjoint).
   *
   * @param evalRects the backtrackable rectangle variables.
   * @param fdvQueue set of changed variables.
   * @param allowZeroLength if true, zero-length rectangles are not excluded from narrowing
   *     (Disjoint semantics); if false, they are excluded (Diff2 semantics).
   * @param checkAreaAlways true when the rectangles must be pairwise non-overlapping, so that the
   *     area checks may add up the rectangles around a rectangle; false when some pairs may
   *     overlap, so that only one rectangle at a time is checked against it.
   */
  protected void narrowRectanglesEval(
      Diff2Var[] evalRects,
      Set<IntVar> fdvQueue,
      boolean allowZeroLength,
      boolean checkAreaAlways) {

    boolean needToNarrow = false;

    for (int l = 0; l < rectangles.length; l++) {
      Rectangle r = rectangles[l];
      RectState state = computeRectangleState(r, allowZeroLength);
      if (!shouldProcessRectangle(state, r, fdvQueue)) {
        continue;
      }

      needToNarrow = needToNarrow || containsChangedVariable(r, fdvQueue);

      List<IntRectangle> usedRect = new ArrayList<>();
      List<Rectangle> profileCandidates = new ArrayList<>();
      List<Rectangle> overlappingRects = new ArrayList<>();
      Rectangle[] rectsToCheck = ((Diff2VarValue) evalRects[l].value()).rects;
      boolean ntN =
          findRectanglesEval(
              rectsToCheck,
              r,
              usedRect,
              profileCandidates,
              overlappingRects,
              fdvQueue,
              allowZeroLength,
              checkAreaAlways);

      needToNarrow = needToNarrow || ntN;

      if (needToNarrow) {
        maybeUpdateEvalRects(evalRects, overlappingRects, l);
        narrowRectangle(r, usedRect, profileCandidates);
      }
    }
  }

  private record RectState(boolean settled, boolean minLengthEq0, int maxLevel) {}

  private RectState computeRectangleState(Rectangle r, boolean allowZeroLength) {
    boolean settled = true;
    boolean minLengthEq0 = false;
    int maxLevel = 0;
    for (int i = 0; i < r.dim; i++) {
      IntDomain rOrigin = r.origin[i].dom();
      IntDomain rLength = r.length[i].dom();
      settled = settled && rOrigin.singleton() && rLength.singleton();
      minLengthEq0 = minLengthEq0 || (allowZeroLength ? rLength.min() < 0 : rLength.min() <= 0);
      int originStamp = rOrigin.stamp();
      int lengthStamp = rLength.stamp();
      if (maxLevel < originStamp) {
        maxLevel = originStamp;
      }
      if (maxLevel < lengthStamp) {
        maxLevel = lengthStamp;
      }
    }
    return new RectState(settled, minLengthEq0, maxLevel);
  }

  private boolean shouldProcessRectangle(RectState state, Rectangle r, Set<IntVar> fdvQueue) {
    // A rectangle fixed at an earlier level has normally been checked already, but when the store
    // raises its level before consistency (Store.raiseLevelBeforeConsistency) the changes made at
    // the earlier level reach this constraint only now, so a changed rectangle is still checked.
    return !state.minLengthEq0()
        && (!state.settled()
            || state.maxLevel() >= currentStore.level
            || containsChangedVariable(r, fdvQueue));
  }

  private void maybeUpdateEvalRects(Diff2Var[] evalRects, List<Rectangle> overlappingRects, int l) {
    if (overlappingRects.size() == ((Diff2VarValue) evalRects[l].value()).rects.length) {
      return;
    }
    Diff2VarValue newRects = new Diff2VarValue();
    newRects.setValue(overlappingRects);
    evalRects[l].update(newRects);
  }

  /**
   * Shared findRectangles implementation for subclasses that use evalRects (Diff2 and Disjoint).
   *
   * @param rectsToCheck the array of rectangles to check against rectangle r.
   * @param r the rectangle being narrowed.
   * @param usedRect output list of used rectangles.
   * @param profileCandidates output list of profile candidate rectangles.
   * @param overlappingRects output list of overlapping rectangles.
   * @param fdvQueue set of changed variables.
   * @param allowZeroLength if true, zero-width occupies space (Disjoint); if false, it does not
   *     (Diff2).
   * @param checkAreaAlways true when the area checks may add up all rectangles around r, false when
   *     only one rectangle at a time is checked against r.
   * @return true if the set of changed variables contains a variable from the overlapping
   *     rectangles.
   */
  @SuppressWarnings("java:S3776") // cognitive complexity inherited from original code
  protected boolean findRectanglesEval(
      Rectangle[] rectsToCheck,
      Rectangle r,
      List<IntRectangle> usedRect,
      List<Rectangle> profileCandidates,
      List<Rectangle> overlappingRects,
      Set<IntVar> fdvQueue,
      boolean allowZeroLength,
      boolean checkAreaAlways) {

    boolean contains = false;

    long area = 0;
    long commonArea = 0;
    int totalNumberOfRectangles = 0;
    int dim = r.dim;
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

    for (Rectangle s : rectsToCheck) {
      boolean overlap = true;

      if (r != s) {

        boolean sChanged = containsChangedVariable(s, fdvQueue);

        IntRectangle useRect = new IntRectangle(dim);
        long sArea = 1;
        long partialCommonArea = 1;

        boolean use = true;
        boolean minLength0 = false;
        int sMin;
        int sMax;
        int start;
        int stop;
        int m = 0;
        int j = 0;
        int[] sOriginMin = new int[dim];
        int[] sOriginMax = new int[dim];
        int[] sLengthMin = new int[dim];

        while (overlap && m < dim) {
          // check if domains of r and s overlap
          IntDomain sOriginIdom = s.origin[m].dom();
          IntDomain sLengthIdom = s.length[m].dom();
          final int sLengthiMin = sLengthIdom.min();
          int sOriginiMax = sOriginIdom.max();
          sMin = sOriginIdom.min();
          sMax = sOriginiMax + sLengthIdom.max();
          overlap = intervalOverlap(rMin[m], rMax[m], sMin, sMax);

          // min start, max stop and min length
          sOriginMin[m] = sMin;
          sOriginMax[m] = sOriginiMax + sLengthiMin;
          sLengthMin[m] = sLengthiMin;

          // check if s occupies some space
          start = sOriginiMax;
          stop = sMin + sLengthiMin;
          if (allowZeroLength ? start <= stop : start < stop) {
            useRect.add(start, stop - start);
            j++;
          } else {
            use = false;
          }

          minLength0 = minLength0 || (sLengthMin[m] <= 0);

          m++;
        }

        if (overlap) {

          overlappingRects.add(s);

          if (use) { // rectangles taking space
            usedRect.add(useRect);
            contains = contains || sChanged;
          }

          if (!minLength0) { // profile candidates
            if (j > 0) {
              profileCandidates.add(s);
              contains = contains || sChanged;
            }

            totalNumberOfRectangles++;
            for (int i = 0; i < dim; i++) {
              if (sOriginMin[i] < startMin[i]) {
                startMin[i] = sOriginMin[i];
              }
              if (sOriginMax[i] > stopMax[i]) {
                stopMax[i] = sOriginMax[i];
              }
              if (minLength[i] > sLengthMin[i]) {
                minLength[i] = sLengthMin[i];
              }

              sArea = sArea * sLengthMin[i];
            }
            area += sArea;
          } // profile candidate end

          // calculate area within rectangle r possible placement, in long: the rectangles can lie
          // more than Integer.MAX_VALUE apart
          for (int i = 0; i < dim; i++) {
            long part = sLengthMin[i];
            if (sOriginMin[i] <= rMin[i]) {
              if (sOriginMax[i] <= rMax[i]) {
                part = Math.max((long) sOriginMin[i] + sLengthMin[i] - rMin[i], 0);
              } else {
                // sOriginMax[i] > rMax[i])
                long rmax = (long) r.origin[i].max() + r.length[i].min();

                long distance1 = (long) sOriginMin[i] + sLengthMin[i] - rMin[i];
                long distance2 = sLengthMin[i] - (sOriginMax[i] - rmax);
                if (distance1 > rmax - rMin[i]) {
                  distance1 = rmax - rMin[i];
                }
                if (distance2 > rmax - rMin[i]) {
                  distance2 = rmax - rMin[i];
                }
                if (distance1 < distance2) {
                  part = Math.max(distance1, 0);
                } else if (distance2 > 0) {
                  part = Math.min(distance2, part);
                } else {
                  part = 0;
                }
              }
            } else // sOriginMin[i] > rMin[i]
            if (sOriginMax[i] > rMax[i]) {
              long distance2 =
                  sLengthMin[i] - (sOriginMax[i] - ((long) r.origin[i].max() + r.length[i].min()));
              if (distance2 > 0) {
                part = Math.min(distance2, part);
              } else {
                part = 0;
              }
            }
            partialCommonArea = partialCommonArea * part;
          }
          commonArea += partialCommonArea;
          // when other rectangles may overlap each other only the area s itself must take within
          // the placement region of r counts
          if (!checkAreaAlways && partialCommonArea + r.minArea() > placementArea(rMin, rMax)) {
            throw Store.failException;
          }
        }
        if (checkAreaAlways && commonArea + r.minArea() > placementArea(rMin, rMax)) {
          throw Store.failException;
        }
      }
    }

    if (checkAreaAlways) { // check whether there is
      // enough room for all rectangles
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
      boolean checkRectNumber = true;
      for (int i = 0; i < startMin.length; i++) {
        long side = (long) stopMax[i] - startMin[i];
        availArea = area(availArea, side);
        if (minLength[i] != 0) {
          rectNumber = area(rectNumber, side / minLength[i]);
        } else {
          checkRectNumber = false;
        }
      }

      if (availArea < area || (checkRectNumber && rectNumber < (totalNumberOfRectangles + 1))) {
        throw Store.failException;
      }
    }

    return contains;
  }

  // the area of the placement region [rMin, rMax) of a rectangle, Long.MAX_VALUE past the long
  // range
  private static long placementArea(int[] rMin, int[] rMax) {
    return area((long) rMax[0] - rMin[0], (long) rMax[1] - rMin[1]);
  }

  // the product of two non-negative sides, Long.MAX_VALUE when it passes the long range
  static long area(long width, long height) {
    long a = width * height;
    return Math.multiplyHigh(width, height) == 0 && a >= 0 ? a : Long.MAX_VALUE;
  }

  record Pair(int min, int max) {}
}
