/*
 * CumulativeUnaryOptional.java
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
import java.util.List;
import java.util.function.ToIntFunction;
import java.util.stream.Stream;
import org.jacop.api.VarMap;
import org.jacop.core.IntVar;
import org.jacop.core.Store;

/**
 * CumulativeUnaryOptional implements the scheduling constraint for unary resources for optional
 * tasks.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class CumulativeUnaryOptional extends CumulativeUnary {

  boolean doOptionalOverload = true;

  final IntVar[] opt;

  final ProfileOptional up;

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param opt variables informing whether the tasks is present or not.
   */
  public CumulativeUnaryOptional(
      IntVar[] starts, IntVar[] durations, IntVar[] resources, IntVar limit, IntVar[] opt) {

    super(starts, durations, resources, limit);

    this.opt = ProfileOptional.checkOptional(opt, starts.length, "CumulativeUnaryOptional");

    up = new ProfileOptional(limit);

    taskSizes = sharedTaskVars(starts, durations, resources, this.opt, limit);

    setScope(
        Stream.concat(
            Stream.concat(
                Stream.concat(Arrays.stream(starts), Arrays.stream(durations)),
                Stream.concat(Arrays.stream(resources), Stream.of(limit))),
            Arrays.stream(this.opt)));
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param opt variables informing whether the tasks is present or not.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false); default
   *     is false
   */
  public CumulativeUnaryOptional(
      IntVar[] starts,
      IntVar[] durations,
      IntVar[] resources,
      IntVar limit,
      IntVar[] opt,
      boolean doProfile) {

    this(starts, durations, resources, limit, opt);

    this.doProfile = doProfile;
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param opt variables informing whether the tasks is present or not.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false);
   * @param doEdgeFind defines whether to do edge finding propagation (true) or not (false); default
   *     is true
   */
  public CumulativeUnaryOptional(
      IntVar[] starts,
      IntVar[] durations,
      IntVar[] resources,
      IntVar limit,
      IntVar[] opt,
      boolean doProfile,
      boolean doEdgeFind) {

    this(starts, durations, resources, limit, opt);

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
   * @param opt variables informing whether the tasks is present or not.
   */
  public CumulativeUnaryOptional(
      List<? extends IntVar> starts,
      List<? extends IntVar> durations,
      List<? extends IntVar> resources,
      IntVar limit,
      List<? extends IntVar> opt) {

    this(
        starts.toArray(IntVar[]::new),
        durations.toArray(IntVar[]::new),
        resources.toArray(IntVar[]::new),
        limit,
        opt.toArray(IntVar[]::new));
  }

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param opt variables informing whether the tasks is present or not.
   * @param doProfile defines whether to do profile-based propagation (true) or not (false); default
   *     is false
   */
  public CumulativeUnaryOptional(
      List<? extends IntVar> starts,
      List<? extends IntVar> durations,
      List<? extends IntVar> resources,
      IntVar limit,
      List<? extends IntVar> opt,
      boolean doProfile) {

    this(
        starts.toArray(IntVar[]::new),
        durations.toArray(IntVar[]::new),
        resources.toArray(IntVar[]::new),
        limit,
        opt.toArray(IntVar[]::new),
        doProfile);
  }

  /**
   * Sets whether to use the overload check with optional tasks, which makes absent the optional
   * tasks that would overload the resource. It is on by default.
   *
   * @param doOptOverload true to enable the check, false otherwise.
   */
  public void doOptionalOverload(boolean doOptOverload) {
    doOptionalOverload = doOptOverload;
  }

  @Override
  void consistencyPass(Store store) {

    sameStartPruning(store);

    if (!doProfile) {
      // the profile bounds the resource use by the limit; edge finding assumes each task fits
      fitTasksInLimit(store);
      if (!doUnaryEdgeFind) {
        checkCompulsoryParts(opt);
      }
    }

    do {

      store.propagationHasOccurred = false;

      if (doProfile) {

        up.sweepPruning(store, tvn, opt);
      }

      if (doOptionalOverload && !store.propagationHasOccurred) {
        optionalOverload(store, opt, true);
        if (doUnaryEdgeFind && !store.propagationHasOccurred) {
          optionalEdgeFind(store, opt);
        }
      }

      if (doUnaryEdgeFind && !store.propagationHasOccurred) {

        TaskView[] tn = filterZeroTasks(tvn);
        if (tn == null) {
          return;
        }
        TaskView[] tr = filterZeroTasks(tvr);

        // the tasks taken into account change with the optional tasks
        boundsChanged();
        unaryRules(store, tn, tr, !doProfile);
      }

    } while (store.propagationHasOccurred);
  }

  /**
   * A present task that occupies the resource uses at most the limit; a task that uses more than
   * the limit is absent or has zero duration.
   *
   * @param store the constraint store.
   */
  @Override
  void fitTasksInLimit(Store store) {
    int limitMax = limit.max();
    for (int i = 0; i < tvn.length; i++) {
      TaskView t = tvn[i];
      if (opt[i].max() == 0) {
        continue;
      }
      if (t.res.min() > limitMax) {
        if (t.dur.min() > 0) {
          opt[i].domain.inMax(store.level, opt[i], 0);
        } else if (opt[i].min() == 1) {
          t.dur.domain.inMax(store.level, t.dur, 0);
        }
      } else if (t.dur.min() > 0 && opt[i].min() == 1) {
        t.res.domain.inMax(store.level, t.res, limitMax);
      }
    }
  }

  @Override
  TaskView[] filterZeroTasks(TaskView[] ts) {

    TaskView[] nonZeroTasks = new TaskView[ts.length];
    int k = 0;

    for (int i = 0; i < ts.length; i++) {
      if (ts[i].exists() && opt[i].min() != 0) {
        nonZeroTasks[k] = ts[i];
        ts[i].index = k++;
      }
    }

    if (k == 0) {
      return null;
    }
    TaskView[] t = new TaskView[k];
    System.arraycopy(nonZeroTasks, 0, t, 0, k);
    return t;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : cumulativeUnaryOptional([ ");
    for (int i = 0; i < taskNormal.length - 1; i++) {
      result.append(taskNormal[i]).append(", ");
    }

    result.append(taskNormal[taskNormal.length - 1]);

    result
        .append(" ]")
        .append(", limit = ")
        .append(limit)
        .append(", ")
        .append(Arrays.asList(opt))
        .append(" )");

    return result.toString();
  }

  @Override
  public CumulativeUnaryOptional copy(VarMap map) {
    IntVar[][] t = taskVariables(map);
    CumulativeUnaryOptional copy =
        withOptionsOf(
            new CumulativeUnaryOptional(
                t[0], t[1], t[2], map.get(limit), map.get(opt), doProfile, doUnaryEdgeFind));
    copy.doOptionalOverload(doOptionalOverload);
    return copy;
  }

  @Override
  IntVar presence(int i) {
    return opt[i];
  }

  @Override
  protected boolean present(int i, ToIntFunction<IntVar> value) {
    return value.applyAsInt(opt[i]) == 1;
  }
}
