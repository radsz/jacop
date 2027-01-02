/*
 * ObstacleObjectFrame.java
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
import java.util.Collection;
import java.util.LinkedList;
import java.util.List;
import java.util.ListIterator;
import org.jacop.core.IntVar;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;

/**
 * This version of the ObstacleObject internal constraint allows the use of multiple d-boxes per
 * shape.
 *
 * @author Marc-Olivier Fleury and Radoslaw Szymanek
 * @version 5.0
 */
public class ObstacleObjectFrame extends InternalConstraint {

  /** It specifies the geost constraint to which this internal constraint belongs to. */
  final Geost geost;

  /** It specifies the geost objection which is the foundation of this obstacle constraint. */
  final GeostObject obstacle;

  /** The selected dimensions are sorted, they were sorted by NonOverlapping external constraint. */
  final int[] selectedDimensions;

  /** It specifies if the time dimension is used within computation. */
  final boolean useTime;

  /** It specifies for each dimension (time included) whether it is selected. */
  final boolean[] selected;

  /**
   * The collection of holes that are included in all possible shapes, enlarged to include the whole
   * domain that can be covered for any feasible choice of the origin.
   */
  private final ArrayList<Dbox> extendedHoles;

  /**
   * The frame is the area that is ensured to be covered by the obstacle, given the domain of its
   * origin variables.
   */
  public List<Dbox> frame;

  // longs: the start of the obstacle less the duration of the object can lie beyond the integers
  long timeSizeOrigin;
  long timeSizeMax;

  /**
   * Whether the current sweep skips the constrained pieces with a side of length 0, set by {@link
   * #isFeasible} for {@link #findContainingOutBox}.
   */
  private boolean skipZeroSides;

  /** It specifies the bounding box of the frame. */
  private Dbox frameBoundingBox;

  /** It computes the area/volume of the frame. */
  private int frameArea;

  /**
   * It creates an internal constraint to enforce non-overlapping relation with this obstacle
   * object.
   *
   * @param geost the geost constraint which this constraint is part of.
   * @param obstacle the obstacle object responsible for this internal constraint.
   * @param selectedDimensions the dimensions on which the constraint is applied
   */
  public ObstacleObjectFrame(Geost geost, GeostObject obstacle, int[] selectedDimensions) {

    this.obstacle = obstacle;

    this.geost = geost;

    this.selectedDimensions = selectedDimensions;

    // check whether time should be used or not
    useTime = selectedDimensions[selectedDimensions.length - 1] == obstacle.dimension;

    selected = new boolean[obstacle.dimension + 1];
    for (int d : selectedDimensions) {
      selected[d] = true;
    }

    extendedHoles = new ArrayList<>();
  }

  /**
   * It checks that this constraint has consistent data structures.
   *
   * @return a string describing the consistency problem with data structures, null if no problem
   *     encountered.
   */
  public String checkInvariants() {

    if (frame == null) {
      return "frame is null";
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

  /** Creates the frame if it does not exist, and clears it if it does. */
  private void clearFrame() {

    if (frame != null) {

      for (Dbox b : frame) {
        Dbox.dispatchBox(b);
      }
      frame.clear();

    } else {
      frame = new LinkedList<>();
      frameBoundingBox = Dbox.newBox(obstacle.dimension);
    }

    frameArea = 0;
  }

  /**
   * Updates the frame given the current values of the object coordinate variables. This method
   * should be called whenever some of the coordinate variables of the associated object change.
   */
  public void updateFrame() {

    if (geost.backtracking && obstacle.isGrounded()) {
      return;
    }

    Dbox domain = Dbox.newBox(obstacle.dimension);
    boolean[] holesExistRef = new boolean[1];
    Dbox boundingBox = computeIntersectionBoundingBox(domain, holesExistRef);
    if (boundingBox == null) {
      return;
    }

    if (!fillDomainFromBoundingBox(domain, boundingBox)) {
      return;
    }
    Dbox.dispatchBox(boundingBox);

    if (!holesExistRef[0]) {
      clearFrame();
      frame.add(domain);
    } else {
      updateFrameWithHoles(domain);
    }

    if (!frame.isEmpty()) {
      Dbox.boundingBox(frame).copyInto(frameBoundingBox);
    }
    // in a long: an area of 0 or less, wrapped, filters the constraint out
    long area = 0;
    for (Dbox frameComponent : frame) {
      area = Math.min(Integer.MAX_VALUE, area + frameComponent.volume());
    }
    frameArea = (int) area;
    if (!frame.isEmpty() && frameArea < Integer.MAX_VALUE) {
      frameArea++;
    }

    if (ASSERTS_ENABLED && checkInvariants() != null) {
      throw new IllegalStateException(String.valueOf(checkInvariants()));
    }
  }

  /** Returns intersection bounding box of all shapes, or null if empty. Sets holesExistRef[0]. */
  private Dbox computeIntersectionBoundingBox(Dbox domain, boolean[] holesExistRef) {
    Dbox boundingBox = null;
    ValueEnumeration vals = obstacle.shapeId.domain.valueEnumeration();
    boolean firstIter = true;
    while (vals.hasMoreElements()) {
      int sid = vals.nextElement();
      Shape shape = geost.getShape(sid);
      if (!shape.holesFromBoundingBox().isEmpty()) {
        holesExistRef[0] = true;
      }
      Dbox shapeBoundingBox = shape.boundingBox();
      if (firstIter) {
        boundingBox = shapeBoundingBox.copyInto(Dbox.newBox(obstacle.dimension));
        firstIter = false;
      } else {
        Dbox inter = boundingBox.intersectWith(shapeBoundingBox);
        if (inter != null) {
          inter.copyInto(boundingBox);
        } else {
          clearFrame();
          Dbox.dispatchBox(domain);
          Dbox.dispatchBox(boundingBox);
          return null;
        }
      }
    }
    return boundingBox;
  }

  /** Fills domain from bounding box. Returns false if domain is invalid (empty). */
  private boolean fillDomainFromBoundingBox(Dbox domain, Dbox boundingBox) {
    for (int i = 0; i < obstacle.dimension; i++) {
      IntVar coordVar = obstacle.coords[i];
      if (!selected[i]) {
        // objects are unbounded in a dimension that is not selected, so the frame does not need
        // a compulsory part there; only its extent in the selected dimensions is used
        // a projection does not depend on the coordinate, which is read as 0 (the extent of a
        // wide domain left the integers, and 4 times it in updateFrameWithHoles)
        domain.origin[i] = boundingBox.origin[i];
        domain.length[i] = boundingBox.length[i];
        continue;
      }
      // in longs: the domain of a coordinate can be wider than Integer.MAX_VALUE
      long compulsory = (long) coordVar.min() + boundingBox.length[i] - coordVar.max();
      if (compulsory < 0) {
        clearFrame();
        Dbox.dispatchBox(domain);
        Dbox.dispatchBox(boundingBox);
        return false;
      }
      domain.origin[i] = coordVar.max() + boundingBox.origin[i];
      domain.length[i] = (int) compulsory;
    }
    return true;
  }

  private void updateFrameWithHoles(Dbox domain) {
    clearFrame();
    // the frame is computed at a scale of 4 from the origin of the domain: 4 times a coordinate
    // near IntDomain.MIN_INT or MAX_INT, or a shape far from the origin, leaves the integers
    int[] base = Arrays.copyOf(domain.origin, obstacle.dimension);
    updateExtendedHoles(base);
    for (int i = 0; i < obstacle.dimension; i++) {
      domain.origin[i] = -1;
      domain.length[i] = domain.length[i] * 4 + 2;
    }
    domain.subtractAll(extendedHoles, frame);
    rescaleFramePieces();
    for (Dbox piece : frame) {
      for (int i = 0; i < obstacle.dimension; i++) {
        piece.origin[i] += base[i];
      }
    }
    for (Dbox b : extendedHoles) {
      Dbox.dispatchBox(b);
    }
    Dbox.dispatchBox(domain);
  }

  private void rescaleFramePieces() {
    ListIterator<Dbox> iterator = frame.listIterator();
    int dim = obstacle.dimension;
    while (iterator.hasNext()) {
      Dbox piece = iterator.next();
      boolean valid = true;
      for (int i = 0; valid && i < dim; i++) {
        if (piece.length[i] == 1) {
          valid = false;
          Dbox.dispatchBox(piece);
          iterator.remove();
        } else {
          // floorMod: the scaled coordinates can be negative, where % 4 gives -1 instead of 3
          int originMod = Math.floorMod(piece.origin[i], 4);
          int end = piece.origin[i] + piece.length[i];
          int endMod = Math.floorMod(end, 4);
          piece.origin[i] =
              originMod == 3
                  ? (int) Math.ceil(piece.origin[i] / 4.0)
                  : (int) Math.floor(piece.origin[i] / 4.0);
          end = endMod <= 1 ? (int) Math.floor(end / 4.0) : (int) Math.ceil(end / 4.0);
          piece.length[i] = end - piece.origin[i];
        }
      }
    }
  }

  private void updateExtendedHoles(int[] base) {

    /*
     * This can be further improved by updating the extended the holes in the only
     * dimension that changed.
     */
    extendedHoles.clear(); // DBoxes are not collected anyway

    final ValueEnumeration vals = obstacle.shapeId.domain.valueEnumeration();
    while (vals.hasMoreElements()) {
      int sid = vals.nextElement();

      Shape shape = geost.getShape(sid);

      Dbox shapeBoundingBox = shape.boundingBox();
      for (Dbox hole : shape.holesFromBoundingBox()) {
        // define coverable domain
        Dbox extendedHole = Dbox.newBox(obstacle.dimension);
        int[] holeDomOrigin = extendedHole.origin;
        int[] holeDomSize = extendedHole.length;

        // preserve scaling by 4
        for (int i = 0; i < obstacle.dimension; i++) {
          // a coordinate in a dimension that is not selected is read as 0, as in the domain
          long min = selected[i] ? obstacle.coords[i].min() : 0;
          long max = selected[i] ? obstacle.coords[i].max() : 0;
          holeDomOrigin[i] =
              (int) (4 * (min + shapeBoundingBox.origin[i] - base[i])) + hole.origin[i];
          holeDomSize[i] = (int) (4 * (max - min)) + hole.length[i];
        }

        extendedHoles.add(extendedHole);
      }
    }
  }

  @Override
  public int[] absInfeasible(Geost.SweepDirection minlex) {
    int[] outPoint = Dbox.getAllocatedInstance(obstacle.dimension + 1).origin;

    if (frame.isEmpty()) {
      return null;
    }

    if (minlex == Geost.SweepDirection.PRUNEMAX) {
      Arrays.fill(outPoint, Integer.MIN_VALUE);
    } else {
      Arrays.fill(outPoint, Integer.MAX_VALUE);
    }

    fillAbsInfeasibleDimensions(minlex, outPoint);
    setAbsInfeasibleTimeDimension(minlex, outPoint);
    return outPoint;
  }

  private void fillAbsInfeasibleDimensions(Geost.SweepDirection minlex, int[] outPoint) {
    int selectedDimIndex = 0;
    for (int i = 0; i < obstacle.dimension; i++) {
      boolean relevant =
          selectedDimIndex < selectedDimensions.length && selectedDimensions[selectedDimIndex] == i;
      if (relevant) {
        selectedDimIndex++;
        outPoint[i] =
            minlex == Geost.SweepDirection.PRUNEMAX
                ? frameBoundingBox.origin[i] + frameBoundingBox.length[i]
                : frameBoundingBox.origin[i];
      } else {
        // the whole space, which includes values beyond IntDomain.MIN_INT..MAX_INT
        outPoint[i] =
            minlex == Geost.SweepDirection.PRUNEMAX ? Integer.MAX_VALUE : Integer.MIN_VALUE;
      }
    }
  }

  private void setAbsInfeasibleTimeDimension(Geost.SweepDirection minlex, int[] outPoint) {
    if (!useTime) {
      outPoint[obstacle.dimension] =
          minlex == Geost.SweepDirection.PRUNEMAX ? Integer.MAX_VALUE : Integer.MIN_VALUE;
      return;
    }
    int up = obstacle.end.max();
    int low = obstacle.start.min();
    if (up < low) {
      outPoint[obstacle.dimension] = 0;
      return;
    }
    if (minlex == Geost.SweepDirection.PRUNEMAX && up == low && up < Integer.MAX_VALUE) {
      up = low + 1;
    }
    outPoint[obstacle.dimension] = minlex == Geost.SweepDirection.PRUNEMIN ? low : up;
  }

  @Override
  public int cardInfeasible() {
    return frameArea;
  }

  @Override
  public Collection<Var> definingVariables() {

    Collection<Var> variables = new ArrayList<>(obstacle.dimension);

    variables.addAll(Arrays.asList(obstacle.coords).subList(0, obstacle.dimension));

    variables.add(obstacle.shapeId);
    variables.add(obstacle.start);
    variables.add(obstacle.duration);
    variables.add(obstacle.end);

    return variables;
  }

  /**
   * It checks if two objects overlap only in the time dimension.
   *
   * @param min the sweep direction for pruning.
   * @param order the lexicographical order for comparison.
   * @param o the geost object to check.
   * @param currentShape the current shape identifier.
   * @param c the coordinates array.
   * @return true if there is no overlap in time dimension, false otherwise.
   */
  protected boolean timeOnlyCheck(
      Geost.SweepDirection min,
      LexicographicalOrder order,
      GeostObject o,
      int currentShape,
      int[] c) {

    if (useTime) {
      // if there is no overlap in time, no need to continue
      if (min == Geost.SweepDirection.PRUNEMIN) {
        // largest possible origin when objects begin to overlap (infeasible)
        timeSizeOrigin = (long) obstacle.start.max() - o.duration.min() + 1;
        // smallest possible end is when placed after the obstacle (feasible)
        if (ASSERTS_ENABLED
            && obstacle.start.min() + obstacle.duration.min() > obstacle.end.min()) {
          throw new IllegalStateException(
              String.valueOf(
                  "time constraint not valid: "
                      + obstacle.start
                      + " + "
                      + obstacle.duration
                      + " <= "
                      + obstacle.end));
        }
        timeSizeMax = obstacle.end.min();
      } else {
        // PRUNEMAX: the outbox has to mark the upper limit of the possible domain (end variable)

        /* in the usual case (not time), we can simply prune the upper bound of the origin domain.
         * However, in this case, since the "length" changes, we really have to consider the maximal
         * ending time.
         */

        timeSizeOrigin = obstacle.start.max() + 1L;
        if (ASSERTS_ENABLED
            && obstacle.start.min() + obstacle.duration.min() > obstacle.end.min()) {
          throw new IllegalStateException("Assertion failed");
        }
        timeSizeMax = (long) obstacle.end.min() + o.duration.min();
      }

      if (timeSizeMax - timeSizeOrigin <= 0) {
        return false;
      }

      // check if point is between bounds, if not return null
      // point cannot be contained in outbox, no need to continue
      return c[obstacle.dimension] >= timeSizeOrigin && c[obstacle.dimension] <= timeSizeMax;

    } else {
      // time is not included in the dimensions, thus the outbox covers the whole space
      timeSizeOrigin = Long.MIN_VALUE;
      timeSizeMax = Long.MAX_VALUE;
      return true;
    }
  }

  /**
   * It sets the time dimension of an outbox to [timeSizeOrigin, timeSizeMax) as computed by {@link
   * #timeOnlyCheck}, as far as an int length allows.
   *
   * @param outBox the outbox.
   * @param c the point.
   * @param dir the sweep direction.
   * @return false if the point is not in that interval.
   */
  protected boolean timeOutBox(Dbox outBox, int[] c, Geost.SweepDirection dir) {
    int t = c[obstacle.dimension];
    if (t < timeSizeOrigin || t >= timeSizeMax) {
      return false;
    }
    outBox.setSpan(obstacle.dimension, timeSizeOrigin, timeSizeMax, t, dir);
    return true;
  }

  @Override
  public Dbox isFeasible(
      Geost.SweepDirection min,
      LexicographicalOrder order,
      GeostObject o,
      int currentShape,
      int[] c) {

    if (o == obstacle || frame.isEmpty()) {
      return null;
    }

    if (!timeOnlyCheck(min, order, o, currentShape, c)) {
      return null;
    }

    if (pointOutsideBoundingBox(c, geost.getShape(currentShape).boundingBox)) {
      return null;
    }

    skipZeroSides = geost.hasZeroSides() && mayJoinBoxes();
    return findContainingOutBox(currentShape, c, min);
  }

  // the origins of a piece of the object that overlap a box of the frame, in longs: next to an
  // obstacle near the ends of the integers they can lie beyond them
  private static long pieceFrom(Dbox framePiece, Dbox constrainedPiece, int i) {
    return (long) framePiece.origin[i]
        - (constrainedPiece.length[i] - 1)
        - constrainedPiece.origin[i];
  }

  private static long pieceTo(Dbox framePiece, Dbox constrainedPiece, int i) {
    return (long) framePiece.origin[i] + framePiece.length[i] - constrainedPiece.origin[i];
  }

  private boolean pointOutsideBoundingBox(int[] c, Dbox otherBb) {
    return pointOutsideOutBox(c, frameBoundingBox, otherBb);
  }

  /**
   * Whether the frame piece forbids nothing for the constrained piece at point c: c lies outside
   * their outbox, or the piece has a side of length 0 and the frame can join several boxes of the
   * obstacle (see {@link #mayJoinBoxes()}).
   */
  private boolean pointOutsidePieceOutBox(int[] c, Dbox framePiece, Dbox constrainedPiece) {
    return skipZeroSides && zeroSide(constrainedPiece)
        || pointOutsideOutBox(c, framePiece, constrainedPiece);
  }

  private boolean pointOutsideOutBox(int[] c, Dbox framePiece, Dbox constrainedPiece) {
    // a dimension that is not selected holds every point
    for (int i : selectedDimensions) {
      if (i < obstacle.dimension
          && (c[i] < pieceFrom(framePiece, constrainedPiece, i)
              || c[i] >= pieceTo(framePiece, constrainedPiece, i))) {
        return true;
      }
    }
    return false;
  }

  private Dbox findContainingOutBox(int currentShape, int[] c, Geost.SweepDirection dir) {
    Dbox outBox = Dbox.getAllocatedInstance(obstacle.dimension + 1);
    if (!timeOutBox(outBox, c, dir)) {
      return null;
    }

    for (Dbox constrainedPiece : geost.getShape(currentShape).boxes) {
      for (Dbox framePiece : frame) {
        if (pointOutsidePieceOutBox(c, framePiece, constrainedPiece)) {
          continue;
        }
        for (int i = 0; i < obstacle.dimension; i++) {
          if (selected[i]) {
            outBox.setSpan(
                i,
                pieceFrom(framePiece, constrainedPiece, i),
                pieceTo(framePiece, constrainedPiece, i),
                c[i],
                dir);
          } else {
            outBox.setWhole(i, c[i], dir);
          }
        }
        if (ASSERTS_ENABLED && outBox.checkInvariants() != null) {
          throw new IllegalStateException(String.valueOf(outBox.checkInvariants()));
        }
        return outBox;
      }
    }
    return null;
  }

  private boolean zeroSide(Dbox piece) {
    for (int i : selectedDimensions) {
      if (i < obstacle.dimension && piece.length[i] == 0) {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether the frame can join several boxes of the obstacle. A piece with a side of length 0 can
   * then lie in the frame on the border between two of those boxes, where it meets neither of them,
   * so the frame forbids nothing for such a piece; Geost checks it against the boxes of the
   * obstacle once both objects are grounded.
   */
  private boolean mayJoinBoxes() {
    ValueEnumeration shapes = obstacle.shapeId.domain.valueEnumeration();
    while (shapes.hasMoreElements()) {
      if (geost.getShape(shapes.nextElement()).boxes.size() > 1) {
        return true;
      }
    }
    return false;
  }

  @Override
  public String toString() {

    return "ObstacleObject(o"
        + obstacle.no
        + ", "
        + Arrays.toString(selectedDimensions)
        + ", "
        + frame.toString();
  }

  @Override
  public boolean isStatic() {
    // if obstacle object is grounded, frame will not change anymore
    return obstacle.isGrounded();
  }

  @Override
  public boolean isSingleUse() {
    return false;
  }
}
