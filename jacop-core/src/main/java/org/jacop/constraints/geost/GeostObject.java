/*
 * GeostObject.java This file is part of JaCoP.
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

package org.jacop.constraints.geost;

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import lombok.Getter;
import lombok.NoArgsConstructor;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * It contains all information about the Geost object as well as functionality to maintain the
 * consistency among time variables.
 *
 * @author Marc-Olivier Fleury and Radoslaw Szymanek
 * @version 5.0
 */
public class GeostObject {

  /**
   * A unique identifier greater or equal to 0. The last object supplied to GeostConstraint should
   * have an identifier equal to n-1, where n is the total number of objects.
   */
  final int no;

  /** It specifies the number of dimensions in this object. */
  final int dimension;

  /**
   * It specifies the coordinates in k-dimensional space at which the object is fixed. It is the
   * origin of the object. The actual starting point of the object depends at the end also on the
   * shape used by the object or in particular the origins of the boxes which constitutes the shape.
   */
  final IntVar[] coords;

  /** It specifies the possible shape ids to be taken by this object. */
  final IntVar shapeId;

  /** It specifies the start time of this object in time dimension. */
  final IntVar start;

  /** It specifies the duration time of this object. */
  final IntVar duration;

  /** It specifies the end time of this object. */
  final IntVar end;

  /**
   * It stores all finite domain variables in connection to this object. E.g. shape variables are
   * one of the objects in the focus of the constraint.
   */
  @Getter public final List<Var> variables;

  /** It specifies the time constraint to execute to ensure that start + duration = end. */
  final TimeBoundConstraint timeConstraint;

  /**
   * For each dimension, the shape ID that provided the minimal lower bound or the maximal
   * upperBound.
   */
  final int[] bestShapeId;

  /** It specifies the number of variables currently grounded. */
  int groundCount;

  /**
   * It constructs a Geost object with all the attributes needed by the Geost constraint.
   *
   * @param no nonnegative unique id of this object.
   * @param coords an array of variables representing the origin (start) of the objects.
   * @param shapeId the variable specifying the shape finite domain variable.
   * @param start it determines the start time of the geost object in terms of time.
   * @param duration finite domain variable specifying the duration of the geost object in terms of
   *     time.
   * @param end finite domain variable specifying the end of the geost object in terms of time.
   */
  public GeostObject(
      int no, IntVar[] coords, IntVar shapeId, IntVar start, IntVar duration, IntVar end) {

    dimension = coords.length;
    this.no = no;
    this.coords = coords;
    this.shapeId = shapeId;
    this.start = start;
    this.duration = duration;
    this.end = end;

    variables = new ArrayList<>();

    variables.addAll(Arrays.asList(coords).subList(0, dimension));

    variables.add(shapeId);
    variables.add(start);
    variables.add(duration);
    variables.add(end);

    this.timeConstraint = new TimeBoundConstraint();

    bestShapeId = new int[dimension + 1]; // +1 because of time
    for (int i = 0; i < dimension + 1; i++) {
      bestShapeId[i] = shapeId.min();
    }

    groundCount = 0;
    // variables fixed already are never reported as grounded by Geost, count them now
    for (Var v : variables) {
      if (v.singleton()) {
        groundCount++;
      }
    }
  }

  /**
   * It is executed as soon as any object variable is grounded.
   *
   * @param variable variable being grounded.
   */
  public final void onGround(Var variable) {
    if (ASSERTS_ENABLED && !variables.contains(variable)) {
      throw new IllegalStateException(
          String.valueOf("grounding " + variable + ", not variable defining " + this));
    }
    groundCount++;
    if (ASSERTS_ENABLED && groundCount > variables.size()) {
      throw new IllegalStateException("Assertion failed");
    }
  }

  /**
   * It is executed as soon as backtracking has occurred making previously grounded variable
   * ungrounded again.
   *
   * @param variable variable being ungrounded.
   */
  public final void onUnGround(Var variable) {
    if (ASSERTS_ENABLED && !variables.contains(variable)) {
      throw new IllegalStateException(
          String.valueOf("ungrounding " + variable + ", not variable defining " + this));
    }
    groundCount--;
    if (ASSERTS_ENABLED && groundCount < 0) {
      throw new IllegalStateException("Assertion failed");
    }
  }

  /**
   * It checks whether the object location is fixed.
   *
   * @return true if the object location is fixed, false otherwise.
   */
  public final boolean isGrounded() {
    return groundCount == variables.size();
  }

  /**
   * Returns a string representation of this geost object.
   *
   * @return string describing the object with its shape, coordinates, and time variables
   */
  @Override
  public String toString() {

    return "Object("
        + shapeId
        + ", "
        + Arrays.toString(coords)
        + ", "
        + start
        + ", "
        + duration
        + ", "
        + end
        + ")";
  }

  /**
   * It contains facility to keep the domain of time variables consistent.
   *
   * @author Marc-Olivier Fleury and Radoslaw Szymanek
   */
  @NoArgsConstructor
  public class TimeBoundConstraint {

    // whether v shifted by shift, and the shift negated, stay ints
    private static boolean shiftFits(IntVar v, long shift) {
      return shift > Integer.MIN_VALUE
          && shift <= Integer.MAX_VALUE
          && v.min() + shift >= Integer.MIN_VALUE
          && v.max() + shift <= Integer.MAX_VALUE;
    }

    private static void in(Store store, IntVar v, long min, long max) {
      if (min > Integer.MAX_VALUE || max < Integer.MIN_VALUE) {
        throw Store.failException;
      }
      v.domain.in(
          store.level,
          v,
          (int) Math.max(min, Integer.MIN_VALUE),
          (int) Math.min(max, Integer.MAX_VALUE));
    }

    /**
     * It evaluates part of the constraint that ensures that start + duration = end.
     *
     * @param store current store
     * @return true if some variable was changed, false otherwise
     */
    public boolean consistencyStartPlusDurationEqEnd(Store store) {

      boolean updated = false;

      do {

        store.propagationHasOccurred = false;

        // a shift is exact only while the shifted values stay ints; else the bounds, in longs
        if (start.singleton()
            && shiftFits(end, -(long) start.value())
            && shiftFits(duration, start.value())) {

          duration.domain.inShift(store.level, duration, end.domain, -start.value());
          end.domain.inShift(store.level, end, duration.domain, start.value());

        } else if (duration.singleton()
            && shiftFits(end, -(long) duration.value())
            && shiftFits(start, duration.value())) {

          start.domain.inShift(store.level, start, end.domain, -duration.value());
          end.domain.inShift(store.level, end, start.dom(), duration.value());

        } else {

          in(store, start, (long) end.min() - duration.max(), (long) end.max() - duration.min());

          in(store, duration, (long) end.min() - start.max(), (long) end.max() - start.min());

          in(store, end, (long) start.min() + duration.min(), (long) start.max() + duration.max());
        }

        if (store.propagationHasOccurred) {
          updated = true;
        }

      } while (store.propagationHasOccurred);

      return updated;
    }

    /**
     * It applies constraint enforcing that duration {@literal >} 0.
     *
     * @param store constraint store in which the geost constraint is imposed at.
     * @return true if a variable was updated, false otherwise
     */
    public boolean consistencyDurationGtZero(Store store) {

      store.propagationHasOccurred = false;
      duration.domain.inMin(store.level, duration, 1);
      return store.propagationHasOccurred;
    }

    @Override
    public String toString() {

      return "TimeBoundConstraint( " + start + " + " + duration + " = " + end + " )";
    }

    /**
     * It returns the corresponding object for which this time constraint corresponds to.
     *
     * @return GeostObject to which this time constraint is connected to.
     */
    public final GeostObject getCorrespondingObject() {
      return GeostObject.this;
    }
  }
}
