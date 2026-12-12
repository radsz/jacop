/*
 * SetMirror.java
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

package org.jacop.set.constraints;

import java.util.Arrays;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.SatisfiedPresent;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetVar;

/**
 * Mirrors a set variable by integer variables for lazy clause generation: a 0/1 variable for the
 * membership of each element of its least upper bound that is not in its greatest lower bound, and
 * a variable for its cardinality. The two are kept equal both ways: this constraint passes the
 * mirror's values to the set, and every change of the set's domain is passed to the mirror at once,
 * inside the constraint that made it ({@link SetVar#domainHasChanged}), so the mirror's atoms get
 * that constraint as reason. The atoms of the mirror then describe the set's domain and stand for
 * it in the generic reasons of the set constraints.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class SetMirror extends Constraint implements SatisfiedPresent, Explainable, PbEncodable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  private final SetVar set;

  private final int[] elements;

  private final IntVar[] members;

  private final IntVar cardinality;

  private final IntVar[] mirror;

  private final Store store;

  // the set's domain when the mirror was made
  private final IntDomain glb;

  private final IntDomain lub;

  /**
   * Creates the mirror of a set variable, with its variables in the set's store, and attaches it to
   * the set. It still has to be imposed.
   *
   * @param set the set variable
   */
  public SetMirror(SetVar set) {
    this(set, openElements(set), null);
  }

  private SetMirror(SetVar set, int[] elements, IntVar[] mirror) {
    checkInputForNullness("set", new Object[] {set});
    this.numberId = idNumber.incrementAndGet();
    this.set = set;
    this.store = set.getStore();
    this.elements = elements;
    SetDomain d = set.domain;
    glb = d.glb().cloneLight();
    lub = d.lub().cloneLight();
    if (mirror == null) {
      mirror = new IntVar[elements.length + 1];
      for (int k = 0; k < elements.length; k++) {
        mirror[k] =
            new IntVar(store, store.freshVariableId(set.id() + "_has_" + elements[k]), 0, 1);
      }
      IntDomain card = d.card();
      mirror[elements.length] =
          new IntVar(store, store.freshVariableId(set.id() + "_card"), card.min(), card.max());
    }
    this.mirror = mirror;
    members = Arrays.copyOf(mirror, elements.length);
    cardinality = mirror[elements.length];
    Var[] scope = Arrays.copyOf(mirror, mirror.length + 1, Var[].class);
    scope[mirror.length] = set;
    setScope(scope);
    SetMirror previous = set.lcgMirror();
    set.setMirror(this);
    if (store.level > 0) {
      // made above the root, the mirror holds the domains of that level: removing the level takes
      // it off the set again, or later changes of the set would still reach its variables
      store.recordChange(
          level -> {
            if (set.lcgMirror() == this) {
              set.setMirror(previous);
            }
          });
    }
  }

  // the elements of the least upper bound that are not in the greatest lower bound
  private static int[] openElements(SetVar set) {
    IntDomain open = set.domain.lub().subtract(set.domain.glb());
    int[] elements = new int[open.getSize()];
    int k = 0;
    for (var e = open.valueEnumeration(); e.hasMoreElements(); k++) {
      elements[k] = e.nextElement();
    }
    return elements;
  }

  /**
   * Copies the set variable into another store, with its domain when this mirror was made, and
   * imposes there its mirror by the given variables.
   *
   * @param target the store of the copy
   * @param mirror the mirror's variables in that store, in the order of {@link #mirrorVariables()}
   * @return the copy of the set variable
   */
  public SetVar copyTo(Store target, IntVar[] mirror) {
    SetVar copy = new SetVar(target, set.id(), new BoundSetDomain(glb, lub));
    target.impose(new SetMirror(copy, elements, mirror));
    return copy;
  }

  /**
   * Returns the integer variables of the mirror: the memberships, then the cardinality.
   *
   * @return the variables
   */
  public IntVar[] mirrorVariables() {
    return mirror;
  }

  /**
   * Returns the membership variable of an element.
   *
   * @param element the element
   * @return the variable, or null for an element that was in the greatest lower bound or outside
   *     the least upper bound when the mirror was made
   */
  public IntVar member(int element) {
    int i = Arrays.binarySearch(elements, element);
    return i >= 0 ? members[i] : null;
  }

  /**
   * Returns the elements that have a membership variable, in increasing order.
   *
   * @return the elements, which must not be changed
   */
  public int[] elements() {
    return elements;
  }

  /**
   * Returns the cardinality variable of the mirror.
   *
   * @return the variable
   */
  public IntVar cardinality() {
    return cardinality;
  }

  /**
   * Returns the set's least upper bound when the mirror was made.
   *
   * @return the domain, which must not be changed
   */
  public IntDomain rootLub() {
    return lub;
  }

  /**
   * Tells whether an element was in the set's greatest lower bound when the mirror was made.
   *
   * @param element the element
   * @return true when it was
   */
  public boolean inRootGlb(int element) {
    return glb.contains(element);
  }

  /**
   * Tells whether an element was in the set's least upper bound when the mirror was made.
   *
   * @param element the element
   * @return true when it was
   */
  public boolean inRootLub(int element) {
    return lub.contains(element);
  }

  /** Passes the set's current domain to the mirror. */
  public void follow() {
    int level = store.level;
    SetDomain d = set.domain;
    IntDomain inSet = d.glb();
    IntDomain mayBeInSet = d.lub();
    for (int i = 0; i < elements.length; i++) {
      // a membership fixed the other way fails, as it may not have reached the set yet
      IntVar b = members[i];
      if (inSet.contains(elements[i])) {
        if (b.min() == 0) {
          b.domain.in(level, b, 1, 1);
        }
      } else if (!mayBeInSet.contains(elements[i]) && b.max() == 1) {
        b.domain.in(level, b, 0, 0);
      }
    }
    IntDomain card = d.card();
    if (cardinality.min() < card.min() || cardinality.max() > card.max()) {
      cardinality.domain.in(level, cardinality, card.min(), card.max());
    }
  }

  @Override
  public void consistency(Store store) {
    int level = store.level;
    for (int i = 0; i < elements.length; i++) {
      IntVar b = members[i];
      if (b.singleton()) {
        SetDomain d = set.domain;
        if (b.value() == 1) {
          if (!d.glb().contains(elements[i])) {
            d.inGlb(level, set, elements[i]);
          }
        } else if (d.lub().contains(elements[i])) {
          d.inLubComplement(level, set, elements[i]);
        }
      }
    }
    IntDomain card = set.domain.card();
    if (cardinality.min() > card.min() || cardinality.max() < card.max()) {
      set.domain.inCardinality(level, set, cardinality.min(), cardinality.max());
    }
    follow();
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    throw new IllegalStateException("Not implemented as more precise variant exists.");
  }

  @Override
  public int getConsistencyPruningEvent(Var v) {
    if (consistencyPruningEvents != null) {
      Integer possibleEvent = consistencyPruningEvents.get(v);
      if (possibleEvent != null) {
        return possibleEvent;
      }
    }
    if (v == set) {
      return SetDomain.ANY;
    }
    return v == cardinality ? IntDomain.BOUND : IntDomain.GROUND;
  }

  /**
   * Explains the atoms the cardinality gives: a membership forced by the cardinality and the
   * memberships known (the elements in, when the cardinality cannot be larger, or the elements out,
   * when it cannot be smaller), and the cardinality's bounds given by the memberships.
   */
  // the greatest lower bound when the mirror was made
  IntDomain rootGlb() {
    return glb;
  }

  // the number of elements in the greatest lower bound when the mirror was made
  int rootGlbSize() {
    return glb.getSize();
  }

  /**
   * Tells whether a variable is one of this mirror's: a membership or the cardinality.
   *
   * @param x the variable
   * @return true when it is
   */
  boolean covers(IntVar x) {
    if (x == cardinality) {
      return true;
    }
    for (IntVar b : members) {
      if (b == x) {
        return true;
      }
    }
    return false;
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    IntVar x = trail.variable(entry);
    int kind = trail.kind(entry);
    if (x == cardinality) {
      if (kind == AtomicTrail.GE) {
        return countBefore(trail, entry, true, null) >= trail.value(entry)
            && addMembers(trail, entry, true, null, out);
      }
      return kind == AtomicTrail.LE
          && elements.length + glb.getSize() - countBefore(trail, entry, false, null)
              <= trail.value(entry)
          && addMembers(trail, entry, false, null, out);
    }
    boolean in = kind == AtomicTrail.GE || (kind == AtomicTrail.NE && trail.value(entry) == 0);
    if (in) {
      // every element not out is in: the elements out leave exactly the minimum cardinality
      int possible = elements.length + glb.getSize() - countBefore(trail, entry, false, x);
      if (possible > trail.minBefore(cardinality, entry)) {
        return false;
      }
      trail.addLowerBound(cardinality, entry, out);
      return addMembers(trail, entry, false, x, out);
    }
    // the elements in already reach the maximum cardinality
    if (countBefore(trail, entry, true, x) < trail.maxBefore(cardinality, entry)) {
      return false;
    }
    trail.addUpperBound(cardinality, entry, out);
    return addMembers(trail, entry, true, x, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    int now = trail.size();
    if (countBefore(trail, now, true, null) > trail.maxBefore(cardinality, now)) {
      trail.addUpperBound(cardinality, now, out);
      return addMembers(trail, now, true, null, out);
    }
    if (elements.length + glb.getSize() - countBefore(trail, now, false, null)
        < trail.minBefore(cardinality, now)) {
      trail.addLowerBound(cardinality, now, out);
      return addMembers(trail, now, false, null, out);
    }
    return false;
  }

  /**
   * Adds to {@code out} the reason of an atom of a constraint that makes x equal to the set's
   * cardinality (CardAeqX): a bound of x or of the cardinality from the other's bound or from the
   * elements in (or out), and a membership forced by a bound of x.
   *
   * @param trail the trail
   * @param entry the entry of the atom
   * @param x the variable equal to the cardinality
   * @param out where the reason entries are added
   * @return false when the atom does not follow this way
   */
  boolean explainCardinalityEqual(AtomicTrail trail, int entry, IntVar x, EntryList out) {
    IntVar y = trail.variable(entry);
    int kind = trail.kind(entry);
    int v = trail.value(entry);
    if (y == x || y == cardinality) {
      IntVar other = y == x ? cardinality : x;
      if (kind == AtomicTrail.GE) {
        if (trail.minBefore(other, entry) >= v) {
          trail.addBoundReaching(other, entry, true, v, out);
          return true;
        }
        return countBefore(trail, entry, true, null) >= v
            && addMembers(trail, entry, true, null, out);
      }
      if (kind == AtomicTrail.LE) {
        if (trail.maxBefore(other, entry) <= v) {
          trail.addBoundReaching(other, entry, false, v, out);
          return true;
        }
        return elements.length + glb.getSize() - countBefore(trail, entry, false, null) <= v
            && addMembers(trail, entry, false, null, out);
      }
      return false;
    }
    if (!covers(y)) {
      return false;
    }
    boolean in = kind == AtomicTrail.GE || (kind == AtomicTrail.NE && v == 0);
    if (in) {
      int possible = elements.length + glb.getSize() - countBefore(trail, entry, false, y);
      if (possible > trail.minBefore(x, entry)) {
        return false;
      }
      trail.addLowerBound(x, entry, out);
      return addMembers(trail, entry, false, y, out);
    }
    if (countBefore(trail, entry, true, y) < trail.maxBefore(x, entry)) {
      return false;
    }
    trail.addUpperBound(x, entry, out);
    return addMembers(trail, entry, true, y, out);
  }

  /**
   * Adds to {@code out} the reason of a failure of a constraint that makes x equal to the set's
   * cardinality: more elements in than x's maximum, or fewer possible than its minimum.
   *
   * @param trail the trail
   * @param x the variable equal to the cardinality
   * @param out where the reason entries are added
   * @return false when the failure is not of this kind
   */
  boolean explainCardinalityEqualFailure(AtomicTrail trail, IntVar x, EntryList out) {
    int now = trail.size();
    for (IntVar c : new IntVar[] {x, cardinality}) {
      if (countBefore(trail, now, true, null) > trail.maxBefore(c, now)) {
        trail.addUpperBound(c, now, out);
        return addMembers(trail, now, true, null, out);
      }
      if (elements.length + glb.getSize() - countBefore(trail, now, false, null)
          < trail.minBefore(c, now)) {
        trail.addLowerBound(c, now, out);
        return addMembers(trail, now, false, null, out);
      }
    }
    if (trail.minBefore(x, now) > trail.maxBefore(cardinality, now)) {
      trail.addLowerBound(x, now, out);
      trail.addUpperBound(cardinality, now, out);
      return true;
    }
    if (trail.maxBefore(x, now) < trail.minBefore(cardinality, now)) {
      trail.addUpperBound(x, now, out);
      trail.addLowerBound(cardinality, now, out);
      return true;
    }
    return false;
  }

  // the elements in (or out) just before a trail position, with those fixed when the mirror was
  // made, leaving out the membership variable skip
  private int countBefore(AtomicTrail trail, int position, boolean in, IntVar skip) {
    int count = in ? glb.getSize() : 0;
    for (IntVar b : members) {
      if (b != skip
          && (in ? trail.minBefore(b, position) >= 1 : trail.maxBefore(b, position) <= 0)) {
        count++;
      }
    }
    return count;
  }

  // adds the atoms of the elements in (or out) just before a trail position
  private boolean addMembers(
      AtomicTrail trail, int position, boolean in, IntVar skip, EntryList out) {
    for (IntVar b : members) {
      if (b == skip) {
        continue;
      }
      if (in && trail.minBefore(b, position) >= 1) {
        trail.addLowerBound(b, position, out);
      } else if (!in && trail.maxBefore(b, position) <= 0) {
        trail.addUpperBound(b, position, out);
      }
    }
    return true;
  }

  @Override
  public boolean satisfied() {
    return grounded();
  }

  @Override
  public String toString() {
    return id() + " : setMirror(" + set + ", " + Arrays.toString(mirror) + ")";
  }

  /** Writes that the cardinality counts the memberships and the elements always in. */
  @Override
  public boolean encode(PbModel model) {
    String[] literals = new String[members.length];
    long[] ones = new long[members.length];
    for (int i = 0; i < members.length; i++) {
      literals[i] = model.atLeast(members[i], 1);
      ones[i] = 1;
    }
    model.sum(
        literals,
        ones,
        new IntVar[] {cardinality},
        new long[] {-1},
        LinearForm.EQ,
        -(long) glb.getSize());
    return true;
  }
}
