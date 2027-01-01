/*
 * Rectangle.java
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

package org.jacop.constraints.diffn;

import java.util.Arrays;
import java.util.List;
import java.util.stream.Stream;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * Defines a rectangle used in the diffn constraint.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class Rectangle {

  /** It specifies the the rectangle. */
  final IntVar[] origin;

  final IntVar[] length;
  int index;

  /**
   * It constructs a rectangle.
   *
   * @param o1 origin in dimension 0
   * @param o2 origin in dimension 1
   * @param l1 length in dimension 0
   * @param l2 length in dimension 1
   */
  public Rectangle(IntVar o1, IntVar o2, IntVar l1, IntVar l2) {
    int dim = 2;
    origin = new IntVar[dim];
    length = new IntVar[dim];
    origin[0] = o1;
    origin[1] = o2;
    length[0] = l1;
    length[1] = l2;
    checkEnds();
  }

  /**
   * It constructs a rectangle.
   *
   * @param list it specifies for each dimension (one after the other) its origin and length.
   */
  public Rectangle(IntVar[] list) {
    int dim = 2;
    origin = new IntVar[dim];
    length = new IntVar[dim];
    for (int i = 0; i < dim; i++) {
      origin[i] = list[i];
      length[i] = list[i + dim];
    }
    checkEnds();
  }

  // the rules of Nooverlap and Diffn compute the ends of a rectangle as ints
  private void checkEnds() {
    for (int i = 0; i < origin.length; i++) {
      Math.addExact(origin[i].max(), length[i].max());
    }
  }

  /**
   * It constructs a rectangle.
   *
   * @param list it specifies for each dimension (one after the other) its origin and length.
   */
  public Rectangle(List<? extends IntVar> list) {
    this(list.toArray(new IntVar[0]));
  }

  /**
   * It returns a stream of all variables from the array of rectangles.
   *
   * @param scope array of rectangles.
   * @return stream containing all origin and length variables from the rectangles.
   */
  public static Stream<Var> getStream(Rectangle[] scope) {
    return Arrays.stream(scope)
        .flatMap(r -> Stream.concat(Arrays.stream(r.origin), Arrays.stream(r.length)));
  }

  IntVar getOrigin(int dim) {
    return origin[dim];
  }

  IntVar getLength(int dim) {
    return length[dim];
  }

  int est(int dim) {
    return origin[dim].min();
  }

  int lst(int dim) {
    return origin[dim].max();
  }

  int ect(int dim) {
    return origin[dim].min() + length[dim].min();
  }

  int lct(int dim) {
    return origin[dim].max() + length[dim].max();
  }

  /*
   * This rectangle and rectangle r must overlap in one dimension
   *
   * @param r the other rectangle
   * @param dim dimension of overlapping
   * @return true if overlapping, false otherwise
   */
  boolean overlap(Rectangle r, int dim) {

    return (lst(dim) < ect(dim) && r.ect(dim) > lst(dim) && ect(dim) > r.lst(dim))
        || (r.lst(dim) < r.ect(dim) && ect(dim) > r.lst(dim) && r.ect(dim) > lst(dim));
  }

  /*
   * This rectangle and rectangle r overlap in both dimensions
   *
   * @param r the other rectangle
   * @return true if overlapping, false otherwise
   */
  boolean doOverlap(Rectangle r) {
    return overlap(r, 0) && overlap(r, 1);
  }

  boolean noOverlap(Rectangle r, int dim) {
    return est(dim) >= r.lct(dim) || r.est(dim) >= lct(dim);
  }

  boolean possibleOverlap(Rectangle r) {
    return !noOverlap(r, 0) && !noOverlap(r, 1);
  }

  boolean instantiatedBefore(Store store) {
    int level = store.level;
    return origin[0].singleton()
        && origin[1].singleton()
        && origin[0].dom().stamp() < level
        && origin[1].dom().stamp() < level
        && length[0].singleton()
        && length[1].singleton()
        && length[0].dom().stamp() < level
        && length[1].dom().stamp() < level;
  }

  /**
   * Checks if the rectangle has width or height zero, so that it may overlap others unless the
   * constraint is strict.
   *
   * @return true if the rectangle has length zero in some dimension
   */
  boolean isEmpty() {
    return length[0].max() == 0 || length[1].max() == 0;
  }

  /**
   * Checks if the rectangle exists (has positive length in both dimensions).
   *
   * @return true if the rectangle has positive length in both dimensions, false otherwise.
   */
  boolean exists() {
    return length[0].min() > 0 && length[1].min() > 0;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder();

    int dim = 2;
    result.append("[").append(index).append(": ");
    for (int i = 0; i < dim; i++) {
      result.append(origin[i]).append(", ");
    }
    for (int i = 0; i < dim; i++) {
      result.append(length[i]);
      if (i < dim - 1) {
        result.append(", ");
      }
    }
    result.append("]");
    return result.toString();
  }
}
