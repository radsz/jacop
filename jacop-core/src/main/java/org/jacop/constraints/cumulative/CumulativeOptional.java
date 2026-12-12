/*
 * CumulativeOptional.java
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
 * CumulativeOptional implements the scheduling constraint for optional tasks.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 * @see <a
 *     href="http://urn.kb.se/resolve?urn=urn:nbn:se:uu:diva-132172">http://urn.kb.se/resolve?urn=urn:nbn:se:uu:diva-132172</a>
 */
public class CumulativeOptional extends Cumulative {

  final IntVar[] opt;

  final ProfileOptional up;

  boolean doOptionalOverload = true;

  /**
   * It creates a cumulative constraint.
   *
   * @param starts variables denoting starts of the tasks.
   * @param durations variables denoting durations of the tasks.
   * @param resources variables denoting resource usage of the tasks.
   * @param limit the overall limit of resources which has to be used.
   * @param opt variables informing whether the tasks is present or not.
   */
  public CumulativeOptional(
      IntVar[] starts, IntVar[] durations, IntVar[] resources, IntVar limit, IntVar[] opt) {

    super(starts, durations, resources, limit);

    this.opt = ProfileOptional.checkOptional(opt, starts.length, "CumulativeOptional");

    up = new ProfileOptional(limit);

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
   */
  public CumulativeOptional(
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
   * Sets whether to use the overload check with optional tasks, which makes absent the optional
   * tasks that would overload the resource. It is on by default.
   *
   * @param doOptOverload true to enable the check, false otherwise.
   */
  public void doOptionalOverload(boolean doOptOverload) {
    doOptionalOverload = doOptOverload;
  }

  @Override
  public void consistency(Store store) {

    do {

      store.propagationHasOccurred = false;
      sameStartPruning(store);

      fitTasksInLimit(store);

      up.sweepPruning(store, taskNormal, opt);

      if (!store.propagationHasOccurred && doOptionalOverload) {
        optionalOverload(store, opt, false);
      }

      if (!store.propagationHasOccurred) {
        energyProp(store);
      }

      if (!store.propagationHasOccurred && doEdgeFind) {
        if (doQuadraticEdgeFind) {
          edgeFindQuad(store);
        } else {
          edgeFind(store);
        }
      }

    } while (store.propagationHasOccurred);
  }

  /**
   * A present task that occupies the resource uses at most the limit; a task that uses more than
   * the limit is absent or has zero duration. The profile only sees a task once it has a compulsory
   * part, so without this a present task using more than the limit was not refuted while its start
   * was open.
   *
   * @param store the constraint store.
   */
  void fitTasksInLimit(Store store) {
    int limitMax = limit.max();
    for (int i = 0; i < taskNormal.length; i++) {
      TaskView t = taskNormal[i];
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

    StringBuilder result = buildToStringPrefix("cumulativeOptional");

    result
        .append(" ]")
        .append(", limit = ")
        .append(limit)
        .append(", ")
        .append(Arrays.asList(opt))
        .append(", quad=")
        .append(doQuadraticEdgeFind)
        .append(" )");

    return result.toString();
  }

  @Override
  public CumulativeOptional copy(VarMap map) {
    IntVar[][] t = taskVariables(map);
    CumulativeOptional copy =
        withOptionsOf(new CumulativeOptional(t[0], t[1], t[2], map.get(limit), map.get(opt)));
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
