/*
 * ObstacleObject.java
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
import java.util.Arrays;

/**
 * This version of the ObstacleObject internal constraint allows the use of multiple d-boxes per
 * shape.
 *
 * @author Marc-Olivier Fleury and Radoslaw Szymanek
 * @version 5.0
 */
public class ObstacleObject extends ObstacleObjectFrame {

  /**
   * It shifts boxes of the given shape as required by the frame. It recomputed always when frame is
   * updated. It allows for faster execution in between frame updates.
   */
  final ArrayList<Dbox> preshiftedElems;

  final int[] lowerAbsInsfeasible;
  final int[] upperAbsInsfeasible;

  /**
   * It is a boolean switch which steers this constraint behavior. It is set to true as soon as
   * frame is not empty.
   */
  boolean frameExists;

  /**
   * It stores the information about the shape, so it does not always have to look for its value
   * inside the domain of shape variable.
   */
  int shapeId;

  /**
   * It constructs an internal constraint to constraint the objects not to overlap with this
   * obstacle object.
   *
   * @param geost the constraint for which this internal constraint has been created.
   * @param obstacle the obstacle object which is responsible for this constraint.
   * @param selectedDimensions the dimensions on which the constraint is applicable.
   */
  public ObstacleObject(Geost geost, GeostObject obstacle, int[] selectedDimensions) {

    super(geost, obstacle, selectedDimensions);

    preshiftedElems = new ArrayList<>();

    if (ASSERTS_ENABLED && !obstacle.shapeId.singleton()) {
      throw new IllegalStateException(
          String.valueOf(
              "Polymorphism not supperted by this simple internal constraint. Use ObstacleObjectFrame instead."));
    }

    shapeId = obstacle.shapeId.value();

    for (Dbox elem : geost.getShape(shapeId).boxes) {
      preshiftedElems.add(elem.copyInto(Dbox.newBox(obstacle.dimension)));
    }

    upperAbsInsfeasible = new int[obstacle.dimension + 1];
    lowerAbsInsfeasible = new int[obstacle.dimension + 1];
  }

  @Override
  public String checkInvariants() {

    if (super.checkInvariants() != null) {
      return super.checkInvariants();
    }

    if (obstacle == null) {
      return "obstacle field is null";
    }

    // make sure the selected dimensions are sorted and have correct values
    int previous = 0;
    for (int i = 0; i < selectedDimensions.length; i++) {
      if (i != 0 && selectedDimensions[i] <= previous) {
        return "selected dimensions "
            + Arrays.toString(selectedDimensions)
            + " are not sorted or not unique";
      }

      previous = selectedDimensions[i];

      if (selectedDimensions[i] < 0 || selectedDimensions[i] > obstacle.dimension) {
        return "incorrect dimension: " + selectedDimensions[i];
      }
    }

    return null;
  }

  @Override
  public int[] absInfeasible(Geost.SweepDirection minlex) {

    if (frameExists) {
      return super.absInfeasible(minlex);
    } else {

      if (minlex == Geost.SweepDirection.PRUNEMAX) {
        return upperAbsInsfeasible;
      } else {
        return lowerAbsInsfeasible;
      }
    }
  }

  @Override
  public int cardInfeasible() {

    if (frameExists) {
      return super.cardInfeasible();
    } else {
      // rough approximation, but consistent among ObstacleObject constraint
      return 1;
    }
  }

  @Override
  public Dbox isFeasible(
      Geost.SweepDirection min,
      LexicographicalOrder order,
      GeostObject o,
      int currentShape,
      int[] c) {

    if (ASSERTS_ENABLED && !obstacle.shapeId.singleton()) {
      throw new IllegalStateException(
          String.valueOf("no support for polymorphism. Use ObstacleObjectFrame instead."));
    }

    if (frameExists) {
      return super.isFeasible(min, order, o, currentShape, c);
    }
    if (o == obstacle) {
      return null;
    }
    if (!timeOnlyCheck(min, order, o, currentShape, c)) {
      return null;
    }
    if (!boundingBoxContainsPoint(c, currentShape)) {
      return null;
    }

    Dbox outBox = Dbox.getAllocatedInstance(obstacle.dimension + 1);
    if (!timeOutBox(outBox, c, min)) {
      return null;
    }

    return findOverlappingOutbox(c, currentShape, outBox, min);
  }

  private boolean boundingBoxContainsPoint(int[] c, int currentShape) {
    Dbox obstacleBb = geost.getShape(shapeId).boundingBox;
    Dbox otherBb = geost.getShape(currentShape).boundingBox;
    int selectedDimIndex = 0;
    // in longs: next to an obstacle near the ends of the integers, the origins can lie beyond them;
    // a dimension that is not selected holds every point
    for (int i = 0; i < obstacle.dimension; i++) {
      if (selectedDimIndex < selectedDimensions.length
          && selectedDimensions[selectedDimIndex] == i) {
        selectedDimIndex++;
        long from =
            (long) obstacleBb.origin[i]
                + obstacle.coords[i].max()
                - otherBb.origin[i]
                - otherBb.length[i]
                + 1;
        long to =
            (long) obstacleBb.origin[i]
                + obstacleBb.length[i]
                + obstacle.coords[i].min()
                - otherBb.origin[i];
        if (c[i] < from || c[i] >= to) {
          return false;
        }
      }
    }
    return true;
  }

  private Dbox findOverlappingOutbox(
      int[] c, int currentShape, Dbox outBox, Geost.SweepDirection dir) {
    for (Dbox constrainedPiece : geost.getShape(currentShape).boxes) {
      for (Dbox preshift : preshiftedElems) {
        if (pieceOutBoxContains(c, constrainedPiece, preshift)) {
          fillOutBoxForPiecePair(outBox, c, constrainedPiece, preshift, dir);
          if (ASSERTS_ENABLED && outBox.checkInvariants() != null) {
            throw new IllegalStateException(String.valueOf(outBox.checkInvariants()));
          }
          return outBox;
        }
      }
    }
    return null;
  }

  // the origins of the piece that overlap the compulsory part of preshift, in longs: next to an
  // obstacle near the ends of the integers they can lie beyond them
  private static long pieceFrom(Dbox constrainedPiece, Dbox preshift, int i) {
    return (long) preshift.origin[i] - constrainedPiece.origin[i] - constrainedPiece.length[i] + 1;
  }

  private static long pieceTo(Dbox constrainedPiece, Dbox preshift, int i) {
    return (long) preshift.length[i] - constrainedPiece.origin[i];
  }

  private boolean pieceOutBoxContains(int[] c, Dbox constrainedPiece, Dbox preshift) {
    for (int i : selectedDimensions) {
      if (i < obstacle.dimension
          && (c[i] < pieceFrom(constrainedPiece, preshift, i)
              || c[i] >= pieceTo(constrainedPiece, preshift, i))) {
        return false;
      }
    }
    return true;
  }

  private void fillOutBoxForPiecePair(
      Dbox outBox, int[] c, Dbox constrainedPiece, Dbox preshift, Geost.SweepDirection dir) {
    for (int i = 0; i < obstacle.dimension; i++) {
      if (selected[i]) {
        outBox.setSpan(
            i,
            pieceFrom(constrainedPiece, preshift, i),
            pieceTo(constrainedPiece, preshift, i),
            c[i],
            dir);
      } else {
        outBox.setWhole(i, c[i], dir);
      }
    }
  }

  @Override
  public String toString() {

    return "ObstacleObject(o" + obstacle.no + ", " + Arrays.toString(selectedDimensions) + ")";
  }

  @Override
  public void updateFrame() {

    // note: frameIsUsed is undefined until the first call to this function (done at initialization)

    super.updateFrame();

    if (frame.isEmpty()) {

      frameExists = false;
      int currentIndex = 0;

      for (Dbox elem : geost.getShape(shapeId).boxes) {

        Dbox preshift = preshiftedElems.get(currentIndex);

        for (int i = 0; i < obstacle.dimension; i++) {
          preshift.origin[i] = elem.origin[i] + obstacle.coords[i].max();
          preshift.length[i] = elem.origin[i] + elem.length[i] + obstacle.coords[i].min();
        }

        currentIndex++;
      }

      // update absolute infeasible points
      Dbox bb = geost.getShape(shapeId).boundingBox;

      for (int i = 0; i < obstacle.dimension; i++) {
        if (selected[i]) {
          upperAbsInsfeasible[i] = obstacle.coords[i].min() + bb.origin[i] + bb.length[i];
          lowerAbsInsfeasible[i] = obstacle.coords[i].max() + bb.origin[i];
        } else {
          // the obstacle forbids the whole extent of a dimension that is not selected, which
          // includes values beyond IntDomain.MIN_INT..MAX_INT
          upperAbsInsfeasible[i] = Integer.MAX_VALUE;
          lowerAbsInsfeasible[i] = Integer.MIN_VALUE;
        }
      }

      upperAbsInsfeasible[obstacle.dimension] = Integer.MAX_VALUE;
      lowerAbsInsfeasible[obstacle.dimension] = Integer.MIN_VALUE;

    } else {
      frameExists = true;
    }

    if (ASSERTS_ENABLED && checkInvariants() != null) {
      throw new IllegalStateException(String.valueOf(checkInvariants()));
    }
  }
}
