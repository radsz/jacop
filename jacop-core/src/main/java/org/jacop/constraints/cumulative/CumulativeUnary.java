/*
 * CumulativeUnary.java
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

package org.jacop.constraints.cumulative;

import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.TimeStampInt;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;

/**
 * CumulativeUnary implements the scheduling constraint for unary resources using the overload
 * check, detectable precedences, not-first/not-last and edge finding of
 *
 * <p>Petr Vilim, "O(n log n) Filtering Algorithms for Unary Resource Constraints", Proceedings of
 * CP-AI-OR 2004,
 *
 * <p>with the overload check and detectable precedences in linear time after sorting on the time
 * line of Fahimi, Ouellet and Quimper, Constraints 23(3), 2018 (see {@link UnaryReasoning}).
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
public class CumulativeUnary extends Cumulative {

  /*
   * Local copies of tasks in normal and reserved views
   */
  final TaskView[] tvn;
  final TaskView[] tvr;
  // the rules of each view; they keep their task orders between calls
  private final UnaryReasoning unaryNormal = new UnaryReasoning();
  private final UnaryReasoning unaryReversed = new UnaryReasoning();
  boolean doProfile;
  boolean doUnaryEdgeFind;
  // the time-table rule for constant durations, created on first use
  private UnaryTimetable timetable;
  private final boolean constantDurations;

  // the rules in the order unaryRules runs them
  private static final int OVERLOAD = 0;
  private static final int DETECTABLE_NORMAL = 1;
  private static final int DETECTABLE_REVERSED = 2;
  private static final int NOT_LAST_NORMAL = 3;
  private static final int NOT_LAST_REVERSED = 4;
  private static final int EDGE_FIND_NORMAL = 5;
  private static final int EDGE_FIND_REVERSED = 6;
  // counts the changes of the bounds seen by the rules; a rule that pruned nothing at the current
  // count would prune nothing again
  private int boundsVersion;
  private final int[] quietAt = new int[EDGE_FIND_REVERSED + 1];
  // the tasks loaded into the rules: all of them, or those left after the fixed tasks that end
  // before all others, which only the time-table of CumulativeUnary must still check
  private boolean leaveOutFixedPrefix;
  private TaskView[] keptNormal = new TaskView[0];
  private TaskView[] keptReversed = new TaskView[0];
  private TaskView[] loadedNormal;
  private TaskView[] loadedReversed;
  private int loadedCount;
  private int[] leftOutTasks = new int[0];
  // with all tasks under the rules (no task can have a zero duration or resource use), the tasks
  // left out stay out in the subtree: leftOutStack[0, leftOut) holds them
  private int[] leftOutStack;
  private int[] stackPosition;
  private TimeStampInt leftOut;
  // the tasks not left out, in the order of their index, which breaks ties in the rules
  private int[] activeTasks;
  private int activeCount;
  private boolean trailLeftOut;
  private boolean firstLoad;
  // a start variable is also a duration, a resource use or a presence, or a duration is also a use
  // or a presence: pruning a start inside a call changes a task the call has already set aside, so
  // the call repeats
  IntVar[] taskSizes;
  private int[] taskSizeBounds;

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false).
   * @param doEdgeFind defines whether to do edge finding propagation (true) or not (false).
   */
  public CumulativeUnary(
      IntVar[] starts,
      IntVar[] durations,
      IntVar[] resources,
      IntVar limit,
      boolean doProfile,
      boolean doEdgeFind) {

    super(starts, durations, resources, limit);
    checkInput(durations, i -> i.min() >= 0, "duration does not allow negative values");
    checkInput(resources, i -> i.min() >= 0, "resource does not allow negative values");
    checkUnary(resources, limit);
    queueIndex = 2;
    constantDurations = grounded(durations);

    tvn = new TaskNormalView[starts.length];
    tvr = super.taskReversed;
    for (int i = 0; i < starts.length; i++) {
      tvn[i] = new TaskNormalView(starts[i], durations[i], resources[i]);
      tvn[i].index = i;
    }

    taskSizes = sharedTaskVars(starts, durations, resources, null, limit);

    if (!doProfile && !doEdgeFind) {
      log.warn("CumulativeUnary has no effect (no propagators defined).");
    }
    this.doProfile = doProfile;
    this.doUnaryEdgeFind = doEdgeFind;
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   */
  public CumulativeUnary(IntVar[] starts, IntVar[] durations, IntVar[] resources, IntVar limit) {
    this(starts, durations, resources, limit, false, true);
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false); default
   *     is false
   */
  public CumulativeUnary(
      IntVar[] starts, IntVar[] durations, IntVar[] resources, IntVar limit, boolean doProfile) {
    this(starts, durations, resources, limit, doProfile, true);
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   */
  public CumulativeUnary(
      List<? extends IntVar> starts,
      List<? extends IntVar> durations,
      List<? extends IntVar> resources,
      IntVar limit) {

    this(
        starts.toArray(IntVar[]::new),
        durations.toArray(IntVar[]::new),
        resources.toArray(IntVar[]::new),
        limit);
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false); default
   *     is false
   */
  public CumulativeUnary(
      List<? extends IntVar> starts,
      List<? extends IntVar> durations,
      List<? extends IntVar> resources,
      IntVar limit,
      boolean doProfile) {

    this(
        starts.toArray(IntVar[]::new),
        durations.toArray(IntVar[]::new),
        resources.toArray(IntVar[]::new),
        limit,
        doProfile);
  }

  /**
   * Checks that the resource is unary: any two tasks that use the resource cannot run at the same
   * time, since the propagation of this constraint never lets them overlap.
   *
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources.
   */
  private static void checkUnary(IntVar[] resources, IntVar limit) {
    // the two smallest positive resource usages of different tasks
    long smallest = Long.MAX_VALUE;
    long nextSmallest = Long.MAX_VALUE;
    for (IntVar r : resources) {
      if (r.max() <= 0) {
        continue;
      }
      long positive = r.min() > 0 ? r.min() : r.dom().nextValue(0);
      if (positive < smallest) {
        nextSmallest = smallest;
        smallest = positive;
      } else if (positive < nextSmallest) {
        nextSmallest = positive;
      }
    }
    if (nextSmallest != Long.MAX_VALUE && smallest + nextSmallest <= limit.max()) {
      throw new IllegalArgumentException(
          "CumulativeUnary requires that no two tasks fit within the limit together, but two tasks"
              + " using "
              + smallest
              + " and "
              + nextSmallest
              + " fit within limit "
              + limit
              + "; use Cumulative instead.");
    }
  }

  /**
   * The durations, resource uses, presences (null when there are none) and the limit, when some
   * variable is both a start and a duration, use, presence or the limit, or a duration, use,
   * presence or the limit is also another of them; null otherwise.
   */
  static IntVar[] sharedTaskVars(
      IntVar[] starts, IntVar[] durations, IntVar[] resources, IntVar[] presences, IntVar limit) {
    Set<IntVar> sizes = Collections.newSetFromMap(new IdentityHashMap<>());
    sizes.addAll(Arrays.asList(durations));
    boolean shared = Arrays.stream(resources).anyMatch(sizes::contains);
    sizes.addAll(Arrays.asList(resources));
    IntVar[] others = presences == null ? new IntVar[0] : presences;
    shared |= Arrays.stream(others).anyMatch(sizes::contains);
    sizes.addAll(Arrays.asList(others));
    // a rule that prunes a start that is also the limit does not wake the constraint up, and the
    // pass already compared the uses with the old limit
    shared |= sizes.contains(limit);
    sizes.add(limit);
    shared |= Arrays.stream(starts).anyMatch(sizes::contains);
    if (!shared) {
      return null;
    }
    IntVar[] result = new IntVar[durations.length + resources.length + others.length + 1];
    System.arraycopy(durations, 0, result, 0, durations.length);
    System.arraycopy(resources, 0, result, durations.length, resources.length);
    System.arraycopy(others, 0, result, durations.length + resources.length, others.length);
    result[result.length - 1] = limit;
    return result;
  }

  // records the bounds of the durations, uses and presences; true if one changed since the last
  // record
  private boolean taskSizesChanged() {
    if (taskSizeBounds == null) {
      taskSizeBounds = new int[2 * taskSizes.length];
    }
    boolean changed = false;
    for (int i = 0; i < taskSizes.length; i++) {
      int min = taskSizes[i].min();
      int max = taskSizes[i].max();
      changed |= taskSizeBounds[2 * i] != min || taskSizeBounds[2 * i + 1] != max;
      taskSizeBounds[2 * i] = min;
      taskSizeBounds[2 * i + 1] = max;
    }
    return changed;
  }

  @Override
  public void consistency(Store store) {
    if (taskSizes == null) {
      consistencyPass(store);
      return;
    }
    taskSizesChanged();
    do {
      consistencyPass(store);
    } while (taskSizesChanged());
  }

  void consistencyPass(Store store) {

    sameStartPruning(store);

    if (!doProfile) {
      // the profile bounds the resource use by the limit; edge finding assumes each task fits
      fitTasksInLimit(store);
      if (!doUnaryEdgeFind) {
        checkCompulsoryParts(null);
      }
    }

    TaskView[] tn = filterZeroTasks(tvn);
    if (tn == null) {
      return;
    }
    TaskView[] tr = filterZeroTasks(tvr);

    boundsChanged();
    // the rules run only after a time-table call that pruned nothing, so the compulsory parts do
    // not overlap when the rules first load the tasks; a rule that fixes overlapping tasks makes
    // the time-table fail in the next pass
    leaveOutFixedPrefix = doProfile;
    trailLeftOut = doProfile && !possibleZeroTasks;
    // the trail of the tasks left out is made at the first call: when the level of that call is
    // removed, it holds no value any more and is made again
    if (leftOut == null || leftOut.pointer4Last < 0) {
      initTasks(store);
    }
    collectActiveTasks();
    do {

      store.propagationHasOccurred = false;

      if (doProfile) {
        unaryProfile(store);
        if (store.propagationHasOccurred) {
          boundsChanged();
        }
      }

      if (doUnaryEdgeFind && !store.propagationHasOccurred) {
        unaryRules(store, tn, tr, !doProfile);
      }

      if (doUnaryEdgeFind && !store.propagationHasOccurred && optionalRules) {
        optionalRules(store);
        if (store.propagationHasOccurred) {
          boundsChanged();
        }
      }

    } while (store.propagationHasOccurred);
  }

  // the overload check and edge finding over optional tasks (uses 0 or positive): off by default,
  // on with -Djacop.cumulative.optionalRules=true. On the optional-interval kit they pruned little
  // and cost 10-30 % of the node rate, so proofs took longer.
  private static final boolean OPTIONAL_RULES =
      "true".equals(System.getProperty("jacop.cumulative.optionalRules"));

  private boolean optionalRules = OPTIONAL_RULES;

  /**
   * Sets whether the overload check and edge finding also run over optional tasks, those whose
   * resource use may be 0 (see {@link #optionalRules(Store)}). Off by default; the system property
   * {@code jacop.cumulative.optionalRules=true} turns it on for every instance.
   *
   * @param on true to run them.
   */
  public void setOptionalRules(boolean on) {
    optionalRules = on;
  }

  private final EnergyReasoning optionalNormal = new EnergyReasoning();
  private final EnergyReasoning optionalReversed = new EnergyReasoning();
  private TaskView[] optionalLoaded;
  private boolean[] optionalIsPresent;
  private IntVar[] optionalUse;
  private int[] optionalTask;

  /**
   * The overload check and edge finding with optional tasks (Vilím, Barták and Čepek, "Extension of
   * O(n log n) filtering algorithms for the unary resource constraint to optional activities",
   * Constraints 10, 2005) for the tasks whose resource use may be 0: their use is their presence.
   * The rules above leave such tasks out. An optional task that the present tasks would overload
   * with, or that edge finding would push past its latest start, gets use 0 ({@link
   * UnaryExplanation#explainAbsent} explains it). Only the uses change, never the starts of
   * optional tasks.
   *
   * @param store the constraint store.
   */
  void optionalRules(Store store) {
    int n = taskNormal.length;
    if (optionalLoaded == null) {
      optionalLoaded = new TaskView[n];
      optionalIsPresent = new boolean[n];
      optionalUse = new IntVar[n];
      optionalTask = new int[n];
    }
    int k = 0;
    boolean anyOptional = false;
    for (int i = 0; i < n; i++) {
      TaskView t = taskNormal[i];
      if (t.dur.min() > 0 && t.res.max() > 0) {
        optionalLoaded[k] = t;
        optionalIsPresent[k] = t.res.min() > 0;
        optionalUse[k] = t.res;
        optionalTask[k] = i;
        anyOptional |= !optionalIsPresent[k];
        k++;
      }
    }
    if (!anyOptional || !windowFitsInt()) {
      return;
    }
    optionalNormal.load(optionalLoaded, k, true);
    optionalNormal.overloadOptional(1, k, optionalIsPresent, optionalUse, store);
    if (store.propagationHasOccurred) {
      return;
    }
    optionalNormal.unaryEdgeFindOptional(k, optionalIsPresent, optionalUse, store);
    if (store.propagationHasOccurred) {
      return;
    }
    for (int q = 0; q < k; q++) {
      optionalLoaded[q] = taskReversed[optionalTask[q]];
    }
    optionalReversed.load(optionalLoaded, k, true);
    optionalReversed.unaryEdgeFindOptional(k, optionalIsPresent, optionalUse, store);
  }

  /**
   * The time-table rule: the unary time-table for constant durations, the general profile
   * otherwise. Both prune the same values.
   *
   * @param store the constraint store.
   */
  void unaryProfile(Store store) {
    if (constantDurations) {
      if (timetable == null) {
        timetable = newTimetable();
      }
      if (leftOut == null || leftOut.pointer4Last < 0) {
        initTasks(store);
        collectActiveTasks();
      }
      if (timetable.prune(store, activeTasks, activeCount)) {
        return;
      }
    }
    profileProp(store);
  }

  private UnaryTimetable newTimetable() {
    int n = taskNormal.length;
    IntVar[] starts = new IntVar[n];
    int[] durs = new int[n];
    IntVar[] uses = new IntVar[n];
    for (int i = 0; i < n; i++) {
      starts[i] = taskNormal[i].start;
      durs[i] = taskNormal[i].dur.value();
      uses[i] = taskNormal[i].res;
    }
    if (cumulativeForConstants == null) {
      return new UnaryTimetable(starts, durs, uses, limit);
    }
    int[] ress = new int[n];
    for (int i = 0; i < n; i++) {
      ress[i] = uses[i].value();
    }
    return new UnaryTimetable(starts, durs, ress, limit);
  }

  /**
   * A task that occupies the resource uses at most the limit, and a task that uses more than the
   * limit does not occupy it (has zero duration).
   *
   * @param store the constraint store.
   */
  /**
   * Without the profile and the unary rules the constraint still rejects two tasks that must run
   * and whose compulsory parts overlap: no two tasks with positive uses fit within the limit, so
   * every fixed schedule that overloads the resource is rejected.
   *
   * @param opt the presence of each task, or null when every task is present.
   */
  void checkCompulsoryParts(IntVar[] opt) {
    for (int i = 0; i < tvn.length; i++) {
      if (!mustRun(tvn[i], opt == null ? null : opt[i])) {
        continue;
      }
      long lstI = tvn[i].start.max();
      long ectI = (long) tvn[i].start.min() + tvn[i].dur.min();
      for (int j = 0; j < i; j++) {
        if (mustRun(tvn[j], opt == null ? null : opt[j])
            && Math.max(lstI, tvn[j].start.max())
                < Math.min(ectI, (long) tvn[j].start.min() + tvn[j].dur.min())) {
          throw Store.failException;
        }
      }
    }
  }

  private static boolean mustRun(TaskView t, IntVar present) {
    return t.dur.min() > 0
        && t.res.min() > 0
        && (present == null || present.min() == 1)
        && t.start.max() < (long) t.start.min() + t.dur.min();
  }

  void fitTasksInLimit(Store store) {
    int limitMax = limit.max();
    for (TaskView t : tvn) {
      if (t.dur.min() > 0) {
        t.res.domain.inMax(store.level, t.res, limitMax);
      } else if (t.res.min() > limitMax) {
        t.dur.domain.inMax(store.level, t.dur, 0);
      }
    }
  }

  /**
   * The overload check (optional), detectable precedences, not-last and edge finding on the normal
   * and the reversed view. Each rule sees the current bounds: the bounds are read once and again
   * only after a rule changed some of them. A rule that pruned nothing is skipped until some bound
   * changes, which saves most of the last pass that only confirms the fixpoint.
   *
   * @param store the constraint store.
   * @param tn the tasks in the normal view.
   * @param tr the same tasks in the reversed view, in the same order.
   * @param overload true to run the overload check first.
   */
  void unaryRules(Store store, TaskView[] tn, TaskView[] tr, boolean overload) {
    boolean changed = store.propagationHasOccurred;
    store.propagationHasOccurred = false;
    boolean loaded = false;
    // the time-table has just pruned nothing, so tasks left out now may stay out
    firstLoad = true;
    for (int rule = overload ? OVERLOAD : DETECTABLE_NORMAL; rule <= EDGE_FIND_REVERSED; rule++) {
      if (quietAt[rule] == boundsVersion) {
        continue;
      }
      if (!loaded) {
        loadViews(tn, tr);
        loaded = true;
      }
      if (loadedCount > 0) {
        runRule(rule, store, loadedNormal, loadedReversed, loadedCount);
      }
      if (store.propagationHasOccurred) {
        store.propagationHasOccurred = false;
        changed = true;
        loaded = false;
        boundsChanged();
      } else {
        quietAt[rule] = boundsVersion;
      }
    }
    store.propagationHasOccurred |= changed;
  }

  /**
   * Tells the rules that the bounds of the tasks may have changed since they last ran, so each of
   * them runs again. A rule is skipped only while no bound changed since it last pruned nothing.
   */
  void boundsChanged() {
    boundsVersion++;
  }

  private void runRule(int rule, Store store, TaskView[] tn, TaskView[] tr, int n) {
    switch (rule) {
      case OVERLOAD -> unaryNormal.overload(n);
      case DETECTABLE_NORMAL -> unaryNormal.detectable(tn, n, store);
      case DETECTABLE_REVERSED -> unaryReversed.detectable(tr, n, store);
      case NOT_LAST_NORMAL -> unaryNormal.notLast(tn, n, store);
      case NOT_LAST_REVERSED -> unaryReversed.notLast(tr, n, store);
      case EDGE_FIND_NORMAL -> unaryNormal.edgeFind(tn, n, store);
      default -> unaryReversed.edgeFind(tr, n, store);
    }
  }

  /**
   * It imposes the constraint; the tasks left out are made again at the first consistency call, so
   * that the same object imposed again after the level of a first imposition was removed does not
   * read their time stamp.
   *
   * @param store the constraint store in which the constraint is imposed.
   */
  @Override
  public void impose(Store store) {
    leftOut = null;
    super.impose(store);
  }

  private void initTasks(Store store) {
    int n = tvn.length;
    leftOutStack = new int[n];
    stackPosition = new int[n];
    Arrays.fill(stackPosition, -1);
    activeTasks = new int[n];
    leftOut = new TimeStampInt(store, 0);
  }

  private boolean isLeftOut(int i) {
    int p = stackPosition[i];
    return p >= 0 && p < leftOut.value() && leftOutStack[p] == i;
  }

  private void collectActiveTasks() {
    int n = tvn.length;
    activeCount = 0;
    for (int i = 0; i < n; i++) {
      if (!trailLeftOut || !isLeftOut(i)) {
        activeTasks[activeCount++] = i;
      }
    }
  }

  // loads the bounds of the tasks into both views, leaving out the fixed tasks that end before the
  // other tasks when the time-table has checked that the compulsory parts do not overlap
  private void loadViews(TaskView[] tn, TaskView[] tr) {
    int n = tn.length;
    if (leaveOutFixedPrefix) {
      if (keptNormal.length < n) {
        keptNormal = new TaskView[n];
        keptReversed = new TaskView[n];
        leftOutTasks = new int[n];
      }
      // without trailing, tn holds the tasks that may use the resource now, in positions 0..n-1
      int[] order = trailLeftOut ? activeTasks : identity(n);
      int count = trailLeftOut ? activeCount : n;
      loadedCount =
          unaryNormal.loadNormalActive(
              tn, tr, order, count, keptNormal, keptReversed, leftOutTasks);
      loadedNormal = keptNormal;
      loadedReversed = keptReversed;
      if (trailLeftOut && firstLoad) {
        leaveOut(unaryNormal.leftOutCount());
      }
    } else {
      unaryNormal.loadNormal(tn, n);
      loadedCount = n;
      loadedNormal = tn;
      loadedReversed = tr;
    }
    firstLoad = false;
    if (loadedCount > 0) {
      unaryReversed.loadReversed(unaryNormal, loadedCount);
    }
  }

  // leaves the tasks just left out by the rules out in the subtree, and of the time-table
  private void leaveOut(int count) {
    if (count == 0) {
      return;
    }
    int top = leftOut.value();
    for (int k = 0; k < count; k++) {
      int i = leftOutTasks[k];
      leftOutStack[top] = i;
      stackPosition[i] = top;
      top++;
    }
    leftOut.update(top);
    collectActiveTasks();
  }

  private int[] identityOrder = new int[0];

  private int[] identity(int n) {
    if (identityOrder.length != n) {
      identityOrder = new int[n];
      for (int i = 0; i < n; i++) {
        identityOrder[i] = i;
      }
    }
    return identityOrder;
  }

  // explains the bounds of the unary rules by precedences, unless -Djacop.lcg.unaryExplain=false
  private static final boolean UNARY_EXPLAIN =
      !"false".equals(System.getProperty("jacop.lcg.unaryExplain"));
  // created on first use, for constant durations only
  private UnaryExplanation unaryExplanation;

  /**
   * Explains a bound of a start time by the tasks that must run before (or after) the task, as the
   * detectable precedences, edge finding and not-first rules found them (see {@link
   * UnaryExplanation}); otherwise by the time table, as {@link CumulativeBasic} does.
   */
  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    if (UNARY_EXPLAIN
        && constantDurations
        && trail.kind(entry) != AtomicTrail.NE
        && getClass() == CumulativeUnary.class) {
      if (unaryExplanation == null) {
        unaryExplanation = new UnaryExplanation(taskNormal, limit);
      }
      int mark = out.size();
      int absent = absentTask(trail, entry);
      if (absent >= 0) {
        // an optional task made absent: by the time table or by the rules over optional tasks,
        // whichever reason is shorter
        absentScratch.clear();
        boolean byRules = unaryExplanation.explainAbsent(trail, entry, absent, absentScratch);
        boolean byTable = super.explain(trail, entry, out);
        if (byRules && (!byTable || absentScratch.size() < out.size() - mark)) {
          out.truncate(mark);
          for (int q = 0; q < absentScratch.size(); q++) {
            out.addFrom(absentScratch, q);
          }
          return true;
        }
        if (byTable) {
          return true;
        }
        out.truncate(mark);
        return false;
      }
      if (unaryExplanation.explain(trail, entry, out)) {
        return true;
      }
      out.truncate(mark);
    }
    return super.explain(trail, entry, out);
  }

  private final EntryList absentScratch = new EntryList();

  // the task whose use the entry sets to 0, or -1
  private int absentTask(AtomicTrail trail, int entry) {
    if (trail.kind(entry) != AtomicTrail.LE || trail.value(entry) > 0) {
      return -1;
    }
    IntVar y = trail.variable(entry);
    int found = -1;
    for (int i = 0; i < taskNormal.length; i++) {
      TaskView t = taskNormal[i];
      if (t.res == y) {
        if (found >= 0 || t.start == y || t.dur == y) {
          return -1;
        }
        found = i;
      }
    }
    return found;
  }

  /**
   * Explains a failure by a task the unary rules push past its latest start (see {@link
   * UnaryExplanation#explainFailure}); otherwise by the time table, as {@link CumulativeBasic}
   * does.
   */
  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    int mark = out.size();
    if (super.explainFailure(trail, out)) {
      return true;
    }
    out.truncate(mark);
    if (UNARY_EXPLAIN && constantDurations && getClass() == CumulativeUnary.class) {
      if (unaryExplanation == null) {
        unaryExplanation = new UnaryExplanation(taskNormal, limit);
      }
      if (unaryExplanation.explainFailure(trail, out)) {
        return true;
      }
      out.truncate(mark);
    }
    return false;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : cumulativeUnary([ ");
    for (int i = 0; i < taskNormal.length - 1; i++) {
      result.append(taskNormal[i]).append(", ");
    }

    result.append(taskNormal[taskNormal.length - 1]);

    result.append(" ]").append(", limit = ").append(limit).append(" )");

    return result.toString();
  }

  @Override
  CumulativeBasic withTasks(IntVar[] s, IntVar[] d, IntVar[] r) {
    return getClass() == CumulativeUnary.class
        ? withUnaryOptions(new CumulativeUnary(s, d, r, limit, doProfile, doUnaryEdgeFind))
        : null;
  }

  @Override
  public Optional<List<Constraint>> simplify() {
    if (getClass() != CumulativeUnary.class) {
      return Optional.empty();
    }
    return simplifyTasks(
        t ->
            withUnaryOptions(
                new CumulativeUnary(t[0], t[1], t[2], limit, doProfile, doUnaryEdgeFind)));
  }

  @Override
  public CumulativeUnary copy(VarMap map) {
    IntVar[][] t = taskVariables(map);
    return withUnaryOptions(
        new CumulativeUnary(t[0], t[1], t[2], map.get(limit), doProfile, doUnaryEdgeFind));
  }

  // the options of this constraint, the rules over optional tasks included, on a copy
  private CumulativeUnary withUnaryOptions(CumulativeUnary copy) {
    CumulativeUnary c = withOptionsOf(copy);
    c.optionalRules = optionalRules;
    return c;
  }
}
