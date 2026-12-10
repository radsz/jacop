/*
 * ForbiddenArea.java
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

package org.jacop.constraints.geost;

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.ArrayList;
import java.util.Collection;
import org.jacop.core.Var;

/**
 * The simplest possible internal constraint: Dbox defining a set of points with which no object can
 * overlap.
 *
 * @author Marc-Olivier Fleury and Radoslaw Szymanek
 * @version 5.0
 */
public class ForbiddenArea extends InternalConstraint {

  // cache area, since it will make cardInfeasible() faster
  final int area;

  final int[] origin;
  final int[] length;

  final Geost geost;

  /**
   * It constructs an internal constraint forbidding an object to be placed within this aread.
   *
   * @param geost the geost constraint in which this internal constraint exists.
   * @param origin the origin of the forbidden area.
   * @param length the length of the forbidden area.
   */
  public ForbiddenArea(Geost geost, int[] origin, int[] length) {
    this.origin = origin;
    this.length = length;

    this.geost = geost;

    // saturated: an area that wrapped to zero or below would filter the constraint out
    area = new Dbox(origin, length).area();

    if (ASSERTS_ENABLED && checkInvariants() != null) {
      throw new IllegalStateException(String.valueOf(checkInvariants()));
    }
  }

  /**
   * It checks whether the ForbiddenArea is consistent.
   *
   * @return It returns the string description of the problem, or null if no problem with data
   *     structure consistency encountered.
   */
  public String checkInvariants() {

    if (origin.length != length.length) {
      return "dimension mismatch";
    }

    for (int i = 0; i < length.length; i++) {
      if (length[i] < 0) {
        return "negative length on dimension " + i;
      }
    }

    return null;
  }

  @Override
  public Dbox isFeasible(
      Geost.SweepDirection min,
      LexicographicalOrder order,
      GeostObject o,
      int currentShape,
      int[] c) {

    // avoid allocating new object if possible
    final int dimension = origin.length;
    Dbox outBox = Dbox.getAllocatedInstance(dimension + 1);

    /*
     * In the simplistic case where only d-boxes are considered, the only action needed
     * is to shift the forbidden area according to the object's size (and internal shift),
     * and adjust the size of the outbox
     *
     * the lexicographical order has no influence
     * the sweep direction has none either
     */

    // in longs: the origins of the piece next to the area can lie beyond the integers
    pieces:
    for (Dbox constrainedPiece : geost.getShape(currentShape).boxes) {

      for (int i = 0; i < dimension; i++) {
        long from = (long) origin[i] - constrainedPiece.length[i] + 1 - constrainedPiece.origin[i];
        long to = (long) origin[i] + length[i] - constrainedPiece.origin[i];
        if (c[i] < from || c[i] >= to) {
          continue pieces;
        }
      }

      for (int i = 0; i < dimension; i++) {
        long from = (long) origin[i] - constrainedPiece.length[i] + 1 - constrainedPiece.origin[i];
        outBox.setSpan(
            i, from, (long) origin[i] + length[i] - constrainedPiece.origin[i], c[i], min);
      }

      // the forbidden area is the same at any time, thus the box covers the whole space in that
      // dimension
      outBox.setWhole(dimension, c[dimension], min);

      if (ASSERTS_ENABLED && outBox.checkInvariants() != null) {
        throw new IllegalStateException(String.valueOf(outBox.checkInvariants()));
      }

      return outBox;
    }

    return null;
  }

  @Override
  public int[] absInfeasible(Geost.SweepDirection minlex) {
    // avoid allocating new object if possible
    final int dimension = origin.length;
    Dbox outBox = Dbox.getAllocatedInstance(dimension + 1);
    int[] outOrigin = outBox.origin;

    if (minlex == Geost.SweepDirection.PRUNEMIN) {

      System.arraycopy(origin, 0, outOrigin, 0, dimension);

      outOrigin[dimension] = Integer.MIN_VALUE;

    } else { // SweepDirection.PRUNEMAX

      for (int i = 0; i < dimension; i++) {
        outOrigin[i] = (int) Math.min(Integer.MAX_VALUE, (long) origin[i] + length[i]);
      }

      outOrigin[dimension] = Integer.MAX_VALUE;
    }
    return outOrigin;
  }

  @Override
  public final int cardInfeasible() {
    return area;
  }

  @Override
  public Collection<Var> definingVariables() {
    return new ArrayList<>(0);
  }

  @Override
  public boolean isStatic() {
    return true;
  }

  @Override
  public boolean isSingleUse() {
    return false;
  }
}
