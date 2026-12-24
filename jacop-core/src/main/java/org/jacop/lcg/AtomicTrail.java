/*
 * AtomicTrail.java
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

package org.jacop.lcg;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import org.jacop.api.RemoveLevelLate;
import org.jacop.constraints.Constraint;
import org.jacop.core.BooleanVar;
import org.jacop.core.DomainChangeRecorder;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.RucopTrace;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * The atomic trail of lazy clause generation: every change of an integer variable's domain,
 * recorded in order as atoms {@code [x >= v]}, {@code [x <= v]} and {@code [x != v]}, each with the
 * store level and the constraint that was propagating ({@link Store#currentConstraint}, null
 * outside propagation). Atoms describe changes from the domains at {@link #attach}: those domains
 * are facts that need no atom.
 *
 * <p>Each variable's entries form a chain, so the atoms that held for a variable at any trail
 * position can be found ({@link #atomsBefore}). That gives the generic reason of a propagation: the
 * atoms of the propagating constraint's variables just before it.
 *
 * <p>Entries above a removed level are dropped when the store backtracks.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class AtomicTrail implements DomainChangeRecorder, RemoveLevelLate {

  /** Atom kind {@code [x >= value]}. */
  public static final int GE = 0;

  /** Atom kind {@code [x <= value]}. */
  public static final int LE = 1;

  /** Atom kind {@code [x != value]}. */
  public static final int NE = 2;

  private final Store store;

  // entries
  private IntVar[] entryVar = new IntVar[256];
  private int[] kind = new int[256];
  private int[] value = new int[256];
  private int[] level = new int[256];
  private Constraint[] reason = new Constraint[256];
  private int[] previous = new int[256]; // the variable's previous entry, or -1
  // the size of the variable's shadow before the entry (incremental shadows only)
  private int[] sizeBefore = new int[256];
  private int size;

  // per variable (by id): the domain the entries so far describe, as its bounds and, when it has
  // holes, its runs; and the last entry
  private int[][] runs = new int[0][]; // the runs (first, last) of a domain with holes
  private int[] numRuns = new int[0]; // values in runs[i]: twice the runs, or 0 without holes
  private int[] shadowSize = new int[0];
  private IntVar removing; // the variable and value of the last removingValue call
  private int removingValue;
  private IntVar changingBounds; // the variable of the last changingBounds call
  private IntVar removingInterval; // the variable and interval of the last removingInterval call
  private int removingMin;
  private int removingMax;
  // the atoms of a change found by directAtoms: kinds and values
  private int[] directKind = new int[16];
  private int[] directValue = new int[16];
  private int numDirect;
  private int[] shadowMin = new int[0];
  private int[] shadowMax = new int[0];
  private int[] rootMin = new int[0];
  private int[] rootMax = new int[0];
  private IntDomain[] root = new IntDomain[0]; // the domain when recording started
  private int[] last = new int[0];
  // the variable's GE entries (at 2 * id) and LE entries (at 2 * id + 1) in trail order, so that
  // the bound before a position is found by binary search instead of a walk along the chain
  private int[][] bounds = new int[0][];
  private int[] numBounds = new int[0];
  // the variable's NE entries in trail order, so that the holes before a position are listed
  // without a walk over its bound entries
  private int[][] holes = new int[0][];
  private int[] numHoles = new int[0];
  // the NE entry of each removed value, so that whether a value was removed before a position is
  // found without a walk along the variable's chain
  private final EntryIndex removals = new EntryIndex();

  // the variables first seen after the trail was created
  private int lateVariables;

  // the store level when the trail was created, the level of the root domains
  private final int rootLevel;

  // boolean variables, which have no store index, by the order they were first seen (index i has
  // number 2 i + 1). A BooleanVar keeps its number itself while this trail owns it; only those
  // another trail took over, and variables without a store index that are no BooleanVar, are in
  // booleanIds (a map of boxed numbers for every boolean variable took 11 MB of the 413 MB of
  // rcpsp_max psp_ubo500_33 during LCG search)
  private final List<IntVar> booleans = new ArrayList<>();
  private final Map<IntVar, Integer> booleanIds = new IdentityHashMap<>();

  // one mark per entry, shared by the explanations that mark entries (see entryMark), and the
  // value of the latest mark
  private int[] entryMarks = new int[0];
  private int entryMark;

  /**
   * Creates the trail and starts recording the changes of every integer variable of the store. The
   * current domains are the facts the atoms are relative to.
   *
   * @param store the store
   */
  public AtomicTrail(Store store) {
    this.store = store;
    this.rootLevel = store.level;
    for (int i = 0; i < store.size(); i++) {
      Var v = store.vars[i];
      if (v instanceof IntVar x) {
        slot(x);
      }
    }
    store.variablesHashMap.values().stream()
        .filter(BooleanVar.class::isInstance)
        .map(BooleanVar.class::cast)
        .sorted((a, b) -> a.id().compareTo(b.id()))
        .forEach(this::slot);
    store.domainChangeRecorder = this;
    store.registerRemoveLevelLateListener(this);
    lateVariables = 0;
  }

  /**
   * Domains with more values than this keep only the bounds of a domain {@link #in} copies into
   * them while the changes are recorded; {@code -Djacop.lcg.holeLimit} changes it.
   */
  public static final int HOLE_LIMIT = Integer.getInteger("jacop.lcg.holeLimit", 10_000);

  /**
   * Whether a shadow is kept up to date from the atoms themselves instead of being copied from the
   * domain after every change and every backtrack ({@code -Djacop.lcg.incrementalShadow}). The runs
   * of a shadow then describe the root domain without the removed values, whatever the bounds, so
   * that undoing an atom on backtrack is a local update.
   */
  static final boolean INCREMENTAL_SHADOW =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.incrementalShadow", "true"));

  // checks every shadow against its domain (testing only)
  static final boolean CHECK_SHADOW = Boolean.getBoolean("jacop.lcg.checkShadow");

  /**
   * Whether the atoms of a change are written from what the domain reports of it ({@link
   * DomainChangeRecorder#changingBounds}, {@link DomainChangeRecorder#removingValue}, {@link
   * DomainChangeRecorder#removingInterval}) and the trail's own removed values, without a shadow of
   * the domain's runs ({@code -Djacop.lcg.directChanges}). A change that moves only the bounds then
   * costs no walk over the holes, and a backtrack no update of the runs.
   */
  static final boolean DIRECT =
      Boolean.parseBoolean(System.getProperty("jacop.lcg.directChanges", "true"));

  // keeps the shadows and compares the atoms of every change with those the direct recording
  // would write (testing only)
  static final boolean CHECK_DIRECT = Boolean.getBoolean("jacop.lcg.checkDirect");

  // whether this trail records directly, and whether it compares the direct atoms with its shadows
  private boolean direct = DIRECT && !CHECK_DIRECT;
  private boolean checkingDirect = CHECK_DIRECT;

  /**
   * Intersects the domain of x with d, as {@code x.domain.in} does, but while a trail records the
   * changes and x has more than {@link #HOLE_LIMIT} values only with the bounds of the
   * intersection. Every value removed between the bounds is a {@code !=} atom with its own
   * literals, so copying a sparse domain into a large one (an equality between a variable of
   * millions of values and one of a few) would make millions of them. The weaker pruning is sound;
   * the holes come once x is small enough.
   *
   * @param store the store
   * @param x the variable
   * @param d the domain x is restricted to
   */
  public static void in(Store store, IntVar x, IntDomain d) {
    if (store.domainChangeRecorder != null && x.getSize() > HOLE_LIMIT) {
      // the bounds of x and d together, so that both bounds of x are values of d
      IntDomain both = x.domain.intersect(d);
      if (both.isEmpty()) {
        x.domain.in(store.level, x, d);
        return;
      }
      x.domain.in(store.level, x, both.min(), both.max());
    } else {
      x.domain.in(store.level, x, d);
    }
  }

  /**
   * Intersects the domain of x with d shifted by shift, as {@code x.domain.inShift} does, but while
   * a trail records the changes and x has more than {@link #HOLE_LIMIT} values only with the bounds
   * of the intersection, as {@link #in} does.
   *
   * @param store the store
   * @param x the variable
   * @param d the domain whose shift x is restricted to
   * @param shift the shift added to the values of d
   */
  public static void inShift(Store store, IntVar x, IntDomain d, int shift) {
    if (store.domainChangeRecorder != null && x.getSize() > HOLE_LIMIT && !d.isEmpty()) {
      IntervalDomain shifted = new IntervalDomain(d.noIntervals());
      for (int i = 0, n = d.noIntervals(); i < n; i++) {
        // in long: values shifted beyond the int range are no values of x
        long lo = Math.max((long) d.leftElement(i) + shift, Integer.MIN_VALUE);
        long hi = Math.min((long) d.rightElement(i) + shift, Integer.MAX_VALUE);
        if (lo <= hi) {
          shifted.unionAdapt((int) lo, (int) hi);
        }
      }
      IntDomain both = x.domain.intersect(shifted);
      if (both.isEmpty()) {
        x.domain.inShift(store.level, x, d, shift);
        return;
      }
      x.domain.in(store.level, x, both.min(), both.max());
    } else {
      x.domain.inShift(store.level, x, d, shift);
    }
  }

  /**
   * Makes x and y equal as far as {@link #in} does: each takes the other's domain until their
   * bounds agree, so that a large one takes only the bounds of a sparse one while a trail records
   * the changes.
   *
   * @param store the store
   * @param x a variable
   * @param y the variable equal to x
   */
  public static void equate(Store store, IntVar x, IntVar y) {
    do {
      in(store, x, y.domain);
      in(store, y, x.domain);
    } while (x.min() != y.min() || x.max() != y.max());
  }

  /**
   * Removes the values of d from the domain of x, as {@code x.domain.inComplement} does, but while
   * a trail records the changes and x has more than {@link #HOLE_LIMIT} values only by moving the
   * bounds of x to its first and last values not in d: removing a wide interval of d from the
   * middle of x would make a {@code !=} atom of every value in it. The holes come once x is small
   * enough.
   *
   * @param store the store
   * @param x the variable
   * @param d the values x is to take none of
   */
  public static void inComplement(Store store, IntVar x, IntDomain d) {
    if (store.domainChangeRecorder != null && x.getSize() > HOLE_LIMIT) {
      IntDomain rest = x.domain.subtract(d);
      if (rest.isEmpty()) {
        x.domain.inComplement(store.level, x, d);
        return;
      }
      x.domain.in(store.level, x, rest.min(), rest.max());
    } else {
      x.domain.inComplement(store.level, x, d);
    }
  }

  /**
   * Returns the number of variables first seen after the trail was created, at their first change
   * or when asked for: their root domain is the domain then, not when they were created.
   *
   * @return the number of such variables
   */
  public int lateVariables() {
    return lateVariables;
  }

  /**
   * Stops recording; a trail attached after this one keeps recording. The Boolean variables it
   * numbered let go of it (they get their numbers back when asked again), so that a trail and the
   * solver it reports to are not kept alive by the model's variables once detached:
   * rcpsp-wet-diverse j90_48_4 under -f kept the whole LCG solver after free search without
   * learning took over.
   */
  public void detach() {
    if (store.domainChangeRecorder == this) {
      store.domainChangeRecorder = null;
    }
    store.removeLevelLateListeners.remove(this);
    for (IntVar x : booleans) {
      if (x instanceof BooleanVar b && b.trailOwner == this) {
        booleanIds.put(b, b.trailId / 2);
        b.trailOwner = null;
      }
    }
  }

  /**
   * Stops recording the store's changes for a while, for search without learning above the level of
   * the root domains; {@link #resume} records them again. The trail keeps its entries and its
   * numbering, and must be resumed at the level it was suspended at, with the store's domains as
   * they were then.
   */
  public void suspend() {
    if (store.domainChangeRecorder == this) {
      store.domainChangeRecorder = null;
    }
  }

  /** Records the store's changes again after {@link #suspend}. */
  public void resume() {
    store.domainChangeRecorder = this;
  }

  /**
   * Keeps shadows of the domains and checks at every change that the atoms written from the
   * domain's report are the atoms of the shadow diff, as {@code -Djacop.lcg.checkDirect} does
   * (testing only). It must be called before any change is recorded.
   */
  void checkDirectChanges() {
    if (size > 0) {
      throw new IllegalStateException("changes were recorded already");
    }
    direct = false;
    checkingDirect = true;
    for (int i = 0; i < root.length; i++) {
      if (root[i] != null) {
        setShadow(i, root[i]);
      }
    }
  }

  /**
   * Returns the number by which this trail knows a variable: twice its store index, or for a {@link
   * BooleanVar}, which has no store index, an odd number given when the trail first sees it.
   *
   * @param x the variable
   * @return its number, at least 0
   */
  public int id(IntVar x) {
    int i = x.index();
    if (i >= 0) {
      return 2 * i;
    }
    if (x instanceof BooleanVar b) {
      if (b.trailOwner != this) {
        if (b.trailOwner instanceof AtomicTrail other) {
          // the other trail keeps the number it gave in its map from now on
          other.booleanIds.put(b, b.trailId / 2);
        }
        Integer known = booleanIds.remove(b);
        b.trailId = 2 * (known != null ? known : newBoolean(b)) + 1;
        b.trailOwner = this;
      }
      return b.trailId;
    }
    return 2 * booleanIds.computeIfAbsent(x, this::newBoolean) + 1;
  }

  private int newBoolean(IntVar x) {
    booleans.add(x);
    return booleans.size() - 1;
  }

  // the root domains kept by leavingRoot, of variables not seen yet
  private final Map<IntVar, IntDomain> rootDomains = new IdentityHashMap<>();

  /**
   * Keeps the domains of the variables created since the trail that are changed in place, before
   * the store's level rises above the trail's root level: a {@link LazyBitSetDomain} has no
   * previous domain that would tell its values at the root level later.
   */
  @Override
  public void leavingRoot() {
    if (store.level != rootLevel) {
      return;
    }
    for (int k = 0; k < store.size(); k++) {
      if (store.vars[k] instanceof IntVar x && x.dom() instanceof LazyBitSetDomain d) {
        int i = id(x);
        if (i >= root.length || root[i] == null) {
          rootDomains.put(x, d.cloneLight());
        }
      }
    }
  }

  private int slot(IntVar x) {
    int i = id(x);
    if (i >= numRuns.length) {
      int n = Math.max(i + 1, 2 * numRuns.length);
      int old = numRuns.length;
      runs = Arrays.copyOf(runs, n);
      numRuns = Arrays.copyOf(numRuns, n);
      shadowSize = Arrays.copyOf(shadowSize, n);
      shadowMin = Arrays.copyOf(shadowMin, n);
      shadowMax = Arrays.copyOf(shadowMax, n);
      rootMin = Arrays.copyOf(rootMin, n);
      rootMax = Arrays.copyOf(rootMax, n);
      root = Arrays.copyOf(root, n);
      last = Arrays.copyOf(last, n);
      Arrays.fill(last, old, n, -1);
      bounds = Arrays.copyOf(bounds, 2 * n);
      numBounds = Arrays.copyOf(numBounds, 2 * n);
      holes = Arrays.copyOf(holes, n);
      numHoles = Arrays.copyOf(numHoles, n);
    }
    if (root[i] == null) {
      lateVariables++;
      // first seen when it changed above the level the trail started at: the root is its domain
      // at that level, before the changes made above it, which backtracking undoes
      IntDomain kept = rootDomains.isEmpty() ? null : rootDomains.remove(x);
      IntDomain d = kept != null && store.level > rootLevel ? kept : x.dom();
      while (d != kept && d.stamp() > rootLevel && d.previousDomain != null) {
        d = d.previousDomain;
      }
      root[i] = d.cloneLight();
      rootMin[i] = root[i].min();
      rootMax[i] = root[i].max();
      setShadow(i, root[i]);
    }
    return i;
  }

  // slot(x) first: it may grow the arrays, which root[slot(x)] would read before
  private IntDomain rootOf(IntVar x) {
    int i = slot(x);
    return root[i];
  }

  // copies a domain into the shadow: its bounds, and its runs when it has holes
  private void setShadow(int i, IntDomain d) {
    int min = d.min();
    int max = d.max();
    shadowMin[i] = min;
    shadowMax[i] = max;
    shadowSize[i] = d.getSize();
    if (d.getSize() == (long) max - min + 1 || direct) {
      numRuns[i] = 0;
      return;
    }
    int[] r = runs[i] == null ? new int[16] : runs[i];
    int n = 0;
    for (int v = min; ; ) {
      int end = d.runEnd(v);
      if (n + 2 > r.length) {
        r = Arrays.copyOf(r, 2 * r.length);
      }
      r[n++] = v;
      r[n++] = end;
      if (end >= max) {
        break;
      }
      v = d.nextValue(end);
    }
    runs[i] = r;
    numRuns[i] = n;
  }

  @Override
  public void removingValue(IntVar x, int value) {
    removing = x;
    removingValue = value;
  }

  @Override
  public void changingBounds(IntVar x) {
    changingBounds = x;
  }

  @Override
  public void removingInterval(IntVar x, int min, int max) {
    removingInterval = x;
    removingMin = min;
    removingMax = max;
  }

  @Override
  public void domainChanged(IntVar x, int event) {
    // what the domain told of this change; a report of another variable is stale
    boolean value = removing == x;
    boolean boundsOnly = changingBounds == x;
    boolean interval = removingInterval == x;
    changingBounds = null;
    removingInterval = null;
    if (direct) {
      removing = null;
      int i = slot(x);
      IntDomain now = x.dom();
      directAtoms(i, now, value, boundsOnly, interval);
      for (int k = 0; k < numDirect; k++) {
        add(x, i, directKind[k], directValue[k]);
      }
      shadowMin[i] = now.min();
      shadowMax[i] = now.max();
      shadowSize[i] = now.getSize();
      return;
    }
    if (checkingDirect) {
      int i = slot(x);
      directAtoms(i, x.dom(), value, boundsOnly, interval);
      int first = size;
      if (INCREMENTAL_SHADOW) {
        domainChangedIncremental(x);
      } else {
        domainChangedCopy(x);
      }
      checkDirect(x, first);
      return;
    }
    if (INCREMENTAL_SHADOW) {
      domainChangedIncremental(x);
      return;
    }
    domainChangedCopy(x);
  }

  // testing only: throws when the entries from first on differ from the atoms directAtoms found
  private void checkDirect(IntVar x, int first) {
    boolean ok = size - first == numDirect;
    for (int k = 0; ok && k < numDirect; k++) {
      ok = kind[first + k] == directKind[k] && value[first + k] == directValue[k];
    }
    if (!ok) {
      StringBuilder b = new StringBuilder("direct atoms of " + x.id() + " " + x.dom() + ":");
      for (int k = 0; k < numDirect; k++) {
        b.append(' ').append(directKind[k]).append('/').append(directValue[k]);
      }
      b.append(" shadow atoms:");
      for (int e = first; e < size; e++) {
        b.append(' ').append(kind[e]).append('/').append(value[e]);
      }
      throw new IllegalStateException(b.toString());
    }
  }

  /**
   * Finds the atoms of a change of variable i, whose domain is now {@code now}, without a shadow of
   * its runs: the bounds moved past shadowMin and shadowMax, then the values between the new bounds
   * that are in the root domain, not in {@code now} and not removed by an entry yet, in increasing
   * order, as the shadow diff writes them. What the domain reported narrows the search for those
   * values: none after a change of the bounds only, the reported value, or the reported interval. A
   * report is trusted only when the counts agree: with the bounds unchanged, the domain lost
   * shadowSize - size values.
   */
  private void directAtoms(
      int i, IntDomain now, boolean value, boolean boundsOnly, boolean interval) {
    numDirect = 0;
    int min = now.min();
    int max = now.max();
    int size = now.getSize();
    boolean sameBounds = min == shadowMin[i] && max == shadowMax[i];
    int lost = shadowSize[i] - size;
    if (value
        && sameBounds
        && lost == 1
        && removingValue > min
        && removingValue < max
        && !now.contains(removingValue)) {
      pushDirect(NE, removingValue);
      return;
    }
    if (min > shadowMin[i]) {
      pushDirect(GE, min);
    }
    if (max < shadowMax[i]) {
      pushDirect(LE, max);
    }
    if (boundsOnly || size == (long) max - min + 1) {
      return;
    }
    int expected = sameBounds ? lost : -1;
    int bounds = numDirect;
    if (interval && sameBounds) {
      directHoles(i, now, Math.max(removingMin, min + 1), Math.min(removingMax, max - 1), expected);
      if (numDirect - bounds == expected) {
        return;
      }
      numDirect = bounds;
    }
    directHoles(i, now, min + 1, max - 1, expected);
  }

  // adds the values of [lo, hi] in the root domain of variable i, not in now and not removed by an
  // entry, until expected of them are found (all when expected is negative)
  private void directHoles(int i, IntDomain now, int lo, int hi, int expected) {
    IntDomain r = root[i];
    int bounds = numDirect;
    int u = lo;
    while (u <= hi) {
      if (now.contains(u)) {
        int end = now.runEnd(u);
        if (end >= hi) {
          return; // also stops end + 1 from wrapping at Integer.MAX_VALUE
        }
        u = end + 1;
        continue;
      }
      int next = now.nextValue(u);
      int end = next > u ? Math.min(next - 1, hi) : hi;
      while (u <= end) {
        if (!r.contains(u)) {
          int n = r.nextValue(u);
          if (n <= u) {
            return;
          }
          u = n;
          continue;
        }
        if (removals.get(i, u) < 0) {
          pushDirect(NE, u);
          if (numDirect - bounds == expected) {
            return;
          }
        }
        u++;
      }
    }
  }

  private void pushDirect(int k, int v) {
    if (numDirect == directKind.length) {
      directKind = Arrays.copyOf(directKind, 2 * numDirect);
      directValue = Arrays.copyOf(directValue, 2 * numDirect);
    }
    directKind[numDirect] = k;
    directValue[numDirect] = v;
    numDirect++;
  }

  // the variant of domainChanged that copies the domain into the shadow after every change
  private void domainChangedCopy(IntVar x) {
    int i = slot(x);
    IntDomain now = x.dom();
    int min = now.min();
    int max = now.max();
    if (x == removing) {
      removing = null;
      if (min == shadowMin[i]
          && max == shadowMax[i]
          && now.getSize() == shadowSize[i] - 1
          && !now.contains(removingValue)
          && removeFromShadow(i, removingValue)) {
        add(x, i, NE, removingValue);
        return;
      }
    }
    if (min > shadowMin[i]) {
      add(x, i, GE, min);
    }
    if (max < shadowMax[i]) {
      add(x, i, LE, max);
    }
    if (now.getSize() < (long) max - min + 1) {
      int n = numRuns[i];
      if (n == 0) {
        // every value of [min, max] was in the domain
        addHoles(x, i, now, min, max);
      } else {
        int[] r = runs[i];
        int k = 0;
        while (r[k + 1] < min) {
          k += 2;
        }
        for (; k < n && r[k] <= max; k += 2) {
          addHoles(x, i, now, Math.max(r[k], min), Math.min(r[k + 1], max));
        }
      }
    }
    setShadow(i, now);
  }

  // the incremental variant of domainChanged: the shadow's runs are the root domain without the
  // removed values (whatever the bounds), and shadowSize counts their values within the bounds
  private void domainChangedIncremental(IntVar x) {
    int i = slot(x);
    IntDomain now = x.dom();
    int min = now.min();
    int max = now.max();
    if (x == removing) {
      removing = null;
      if (min == shadowMin[i]
          && max == shadowMax[i]
          && now.getSize() == shadowSize[i] - 1
          && !now.contains(removingValue)
          && removeFromShadow(i, removingValue)) {
        add(x, i, NE, removingValue);
        sizeBefore[size - 1] = shadowSize[i] + 1;
        if (CHECK_SHADOW) {
          checkShadow(i, now);
        }
        return;
      }
    }
    boolean full = now.getSize() == (long) max - min + 1;
    if (min > shadowMin[i]) {
      add(x, i, GE, min);
      if (!full) {
        shadowSize[i] -= countRuns(i, shadowMin[i], min - 1);
      }
      shadowMin[i] = min;
    }
    if (max < shadowMax[i]) {
      add(x, i, LE, max);
      if (!full) {
        shadowSize[i] -= countRuns(i, max + 1, shadowMax[i]);
      }
      shadowMax[i] = max;
    }
    int size = now.getSize();
    if (full) {
      // no value of [min, max] is missing, so none was removed there now
      shadowSize[i] = size;
    } else if (size != shadowSize[i]) {
      int n = numRuns[i];
      if (n == 0) {
        addHoles(x, i, now, min, max);
      } else {
        int[] r = runs[i];
        int k = firstRunEndingAtOrAfter(r, n, min);
        for (; k < n && r[k] <= max; k += 2) {
          addHoles(x, i, now, Math.max(r[k], min), Math.min(r[k + 1], max));
        }
      }
      spliceRuns(i, now, min, max);
      shadowSize[i] = size;
    }
    if (CHECK_SHADOW) {
      checkShadow(i, now);
    }
  }

  // the index (even) of the first run of variable i's shadow that ends at or after v, or numRuns
  private static int firstRunEndingAtOrAfter(int[] r, int n, int v) {
    int lo = 0;
    int hi = n / 2; // runs [lo, hi) are candidates
    while (lo < hi) {
      int mid = (lo + hi) >>> 1;
      if (r[2 * mid + 1] < v) {
        lo = mid + 1;
      } else {
        hi = mid;
      }
    }
    return 2 * lo;
  }

  // the number of values of variable i's shadow runs in [lo, hi]
  private int countRuns(int i, int lo, int hi) {
    if (lo > hi) {
      return 0;
    }
    int n = numRuns[i];
    if (n == 0) {
      return Math.max(0, Math.min(hi, rootMax[i]) - Math.max(lo, rootMin[i]) + 1);
    }
    int[] r = runs[i];
    int c = 0;
    for (int k = firstRunEndingAtOrAfter(r, n, lo); k < n && r[k] <= hi; k += 2) {
      c += Math.min(hi, r[k + 1]) - Math.max(lo, r[k]) + 1;
    }
    return c;
  }

  // replaces the runs of variable i's shadow within [min, max] by the runs of d there
  private void spliceRuns(int i, IntDomain d, int min, int max) {
    int n = numRuns[i];
    int[] r = runs[i];
    if (n == 0) {
      if (r == null || r.length < 2) {
        r = new int[16];
        runs[i] = r;
      }
      r[0] = rootMin[i];
      r[1] = rootMax[i];
      n = 2;
    }
    int first = firstRunEndingAtOrAfter(r, n, min);
    int end = first; // the first run starting after max
    while (end < n && r[end] <= max) {
      end += 2;
    }
    // the parts of runs first and end - 2 outside [min, max] stay
    int[] mid = scratch;
    int m = 0;
    if (first < n && r[first] < min) {
      mid = ensure(mid, m + 2);
      mid[m++] = r[first];
      mid[m++] = min - 1;
    }
    for (int v = min; ; ) {
      int e = d.runEnd(v);
      mid = ensure(mid, m + 2);
      mid[m++] = v;
      mid[m++] = e;
      if (e >= max) {
        break;
      }
      v = d.nextValue(e);
    }
    if (end > first && r[end - 1] > max) {
      mid = ensure(mid, m + 2);
      mid[m++] = max + 1;
      mid[m++] = r[end - 1];
    }
    scratch = mid;
    int total = n - (end - first) + m;
    if (total > r.length) {
      r = Arrays.copyOf(r, Math.max(total, 2 * r.length));
      runs[i] = r;
    }
    System.arraycopy(r, end, r, first + m, n - end);
    System.arraycopy(mid, 0, r, first, m);
    numRuns[i] = total;
  }

  private int[] scratch = new int[16];

  private static int[] ensure(int[] a, int n) {
    return n <= a.length ? a : Arrays.copyOf(a, 2 * n);
  }

  // undoes a bound atom of kind k of variable i, the last one of its entries, on shadowMin or
  // shadowMax
  private void undoBounds(int i, int k) {
    if (k == GE) {
      int b = 2 * i;
      shadowMin[i] = numBounds[b] > 0 ? value[bounds[b][numBounds[b] - 1]] : rootMin[i];
    } else if (k == LE) {
      int b = 2 * i + 1;
      shadowMax[i] = numBounds[b] > 0 ? value[bounds[b][numBounds[b] - 1]] : rootMax[i];
    }
  }

  // undoes the atom (kind k, value v) of variable i, the last one of its entries, on the shadow
  private void undoShadow(int i, int k, int v) {
    if (k == GE) {
      int b = 2 * i;
      shadowMin[i] = numBounds[b] > 0 ? value[bounds[b][numBounds[b] - 1]] : rootMin[i];
    } else if (k == LE) {
      int b = 2 * i + 1;
      shadowMax[i] = numBounds[b] > 0 ? value[bounds[b][numBounds[b] - 1]] : rootMax[i];
    } else {
      insertRun(i, v);
    }
  }

  // adds value v, not in them, to variable i's shadow runs
  private void insertRun(int i, int v) {
    int n = numRuns[i];
    int[] r = runs[i];
    int k = firstRunEndingAtOrAfter(r, n, v); // the first run after v
    boolean joinsBefore = k > 0 && r[k - 1] == v - 1;
    boolean joinsAfter = k < n && r[k] == v + 1;
    if (joinsBefore && joinsAfter) {
      r[k - 1] = r[k + 1];
      System.arraycopy(r, k + 2, r, k, n - k - 2);
      numRuns[i] = n - 2;
    } else if (joinsBefore) {
      r[k - 1] = v;
    } else if (joinsAfter) {
      r[k] = v;
    } else {
      if (n + 2 > r.length) {
        r = Arrays.copyOf(r, 2 * r.length);
        runs[i] = r;
      }
      System.arraycopy(r, k, r, k + 2, n - k);
      r[k] = v;
      r[k + 1] = v;
      numRuns[i] = n + 2;
    }
  }

  // testing only: throws when the shadow of x is not its domain
  void checkShadow(IntVar x) {
    checkShadow(slot(x), x.dom());
  }

  // testing only: throws when the shadow of variable i is not domain d
  private void checkShadow(int i, IntDomain d) {
    int lo = shadowMin[i];
    int hi = shadowMax[i];
    boolean ok = lo == d.min() && hi == d.max() && shadowSize[i] == d.getSize();
    for (long w = lo; ok && w <= hi; w++) {
      int v = (int) w;
      ok = d.contains(v) == (countRuns(i, v, v) == 1);
    }
    if (!ok) {
      throw new IllegalStateException(
          "shadow of "
              + entryVarName(i)
              + " ["
              + lo
              + ", "
              + hi
              + "] size "
              + shadowSize[i]
              + " differs from "
              + d);
    }
  }

  private String entryVarName(int i) {
    return last[i] >= 0 && entryVar[last[i]] != null ? entryVar[last[i]].id() : "#" + i;
  }

  /**
   * Removes an inner value from a shadow without rebuilding it; false when the value is not in the
   * shadow. The bounds stay.
   */
  private boolean removeFromShadow(int i, int v) {
    if (v <= shadowMin[i] || v >= shadowMax[i]) {
      return false;
    }
    int n = numRuns[i];
    int[] r = runs[i];
    int k;
    if (n == 0) {
      if (r == null) {
        r = new int[16];
        runs[i] = r;
      }
      r[0] = INCREMENTAL_SHADOW ? rootMin[i] : shadowMin[i];
      r[1] = INCREMENTAL_SHADOW ? rootMax[i] : shadowMax[i];
      n = 2;
      k = 0;
    } else {
      int lo = 0;
      int hi = n / 2 - 1; // the run containing v, by binary search over first values
      while (lo < hi) {
        int mid = (lo + hi + 1) >>> 1;
        if (r[2 * mid] <= v) {
          lo = mid;
        } else {
          hi = mid - 1;
        }
      }
      k = 2 * lo;
      if (v < r[k] || v > r[k + 1]) {
        return false;
      }
    }
    if (r[k] == v && r[k + 1] == v) {
      System.arraycopy(r, k + 2, r, k, n - k - 2);
      n -= 2;
    } else if (r[k] == v) {
      r[k] = v + 1;
    } else if (r[k + 1] == v) {
      r[k + 1] = v - 1;
    } else {
      if (n + 2 > r.length) {
        r = Arrays.copyOf(r, 2 * r.length);
        runs[i] = r;
      }
      System.arraycopy(r, k + 2, r, k + 4, n - k - 2);
      r[k + 2] = v + 1;
      r[k + 3] = r[k + 1];
      r[k + 1] = v - 1;
      n += 2;
    }
    numRuns[i] = n;
    shadowSize[i]--;
    return true;
  }

  // adds an entry for each value of [lo, hi], all in the domain before, that is not in it now
  private void addHoles(IntVar x, int i, IntDomain now, int lo, int hi) {
    if (now.contains(lo, hi)) {
      return;
    }
    // stops at hi, so that end + 1 never wraps at Integer.MAX_VALUE
    for (int u = lo; ; ) {
      int end;
      if (now.contains(u)) {
        end = now.runEnd(u);
      } else {
        int next = now.nextValue(u);
        end = next > u ? Math.min(next - 1, hi) : hi;
        for (; u < end; u++) {
          add(x, i, NE, u);
        }
        add(x, i, NE, end);
      }
      if (end >= hi) {
        return;
      }
      u = end + 1;
    }
  }

  private void add(IntVar x, int i, int k, int v) {
    if (size == entryVar.length) {
      int n = 2 * size;
      entryVar = Arrays.copyOf(entryVar, n);
      kind = Arrays.copyOf(kind, n);
      value = Arrays.copyOf(value, n);
      level = Arrays.copyOf(level, n);
      reason = Arrays.copyOf(reason, n);
      previous = Arrays.copyOf(previous, n);
      sizeBefore = Arrays.copyOf(sizeBefore, n);
    }
    entryVar[size] = x;
    kind[size] = k;
    value[size] = v;
    level[size] = store.level;
    Constraint propagating = store.currentConstraint;
    reason[size] = propagating == null ? null : propagating.reasonOwner();
    previous[size] = last[i];
    sizeBefore[size] = shadowSize[i];
    if (RucopTrace.ATOMS) {
      traceAtom(x, k, v);
    }
    last[i] = size;
    if (k == NE) {
      removals.put(i, v, size);
      if (holes[i] == null) {
        holes[i] = new int[8];
      } else if (numHoles[i] == holes[i].length) {
        holes[i] = Arrays.copyOf(holes[i], 2 * numHoles[i]);
      }
      holes[i][numHoles[i]++] = size;
    } else {
      int b = 2 * i + k;
      if (bounds[b] == null) {
        bounds[b] = new int[8];
      } else if (numBounds[b] == bounds[b].length) {
        bounds[b] = Arrays.copyOf(bounds[b], 2 * numBounds[b]);
      }
      bounds[b][numBounds[b]++] = size;
    }
    size++;
  }

  @Override
  public void removeLevelLate(int removedLevel) {
    // a report whose change failed is no report of a later change
    removing = null;
    changingBounds = null;
    removingInterval = null;
    if (size > 0 && level[size - 1] >= removedLevel) {
      epoch++;
    }
    while (size > 0 && level[size - 1] >= removedLevel) {
      size--;
      IntVar x = entryVar[size];
      int i = id(x);
      last[i] = previous[size];
      if (kind[size] != NE) {
        numBounds[2 * i + kind[size]]--;
      } else {
        removals.remove(i, value[size]);
        numHoles[i]--;
      }
      if (direct) {
        undoBounds(i, kind[size]);
        shadowSize[i] = sizeBefore[size];
      } else if (INCREMENTAL_SHADOW) {
        undoShadow(i, kind[size], value[size]);
        shadowSize[i] = sizeBefore[size];
        if (CHECK_SHADOW && !deferring && (last[i] < 0 || level[last[i]] < removedLevel)) {
          checkShadow(i, x.dom());
        }
      } else if (last[i] < 0 || level[last[i]] < removedLevel) {
        // the variable's last removed entry: its domain is restored
        if (deferring) {
          if (!stale[i]) {
            stale[i] = true;
            if (numStale == staleVars.length) {
              staleVars = Arrays.copyOf(staleVars, 2 * numStale);
            }
            staleVars[numStale++] = x;
          }
        } else {
          setShadow(i, x.dom());
        }
      }
      entryVar[size] = null;
      reason[size] = null;
    }
  }

  // while a backtrack over several levels is under way, the shadows of the variables it restores
  // are copied once at its end instead of at each level: a variable with many holes changed at
  // each of thousands of levels made the final backtrack of debruijn_binary 04_06 copy its runs
  // at every level (60 % of a 40 s run)
  private boolean deferring;

  // the number of backtracks that removed entries
  private int epoch;
  private boolean[] stale = new boolean[0];
  private IntVar[] staleVars = new IntVar[16];
  private int numStale;

  /**
   * Starts a backtrack over several levels: until {@link #endBacktrack}, the levels removed copy no
   * domain into the shadows, and no domain may change.
   */
  public void beginBacktrack() {
    if (stale.length < numRuns.length) {
      stale = Arrays.copyOf(stale, numRuns.length);
    }
    deferring = true;
  }

  /** Ends a backtrack begun by {@link #beginBacktrack}: the restored domains go to the shadows. */
  public void endBacktrack() {
    deferring = false;
    for (int k = 0; k < numStale; k++) {
      IntVar x = staleVars[k];
      staleVars[k] = null;
      int i = id(x);
      stale[i] = false;
      setShadow(i, x.dom());
    }
    numStale = 0;
  }

  /**
   * Starts a new mark of the entries before a position, for an explanation that keeps one flag per
   * entry: entry e is marked when {@code entryMarks()[e]} equals the returned value. The array is
   * shared by all explanations of this trail, so that one array as long as the trail serves them
   * all instead of one per constraint. A mark is valid until the next call, so an explanation must
   * not start another explanation that marks entries while it uses its own.
   *
   * @param position the number of entries that can be marked
   * @return the value of the new mark
   */
  public int newEntryMark(int position) {
    if (entryMarks.length < position) {
      int length = Math.max(Math.max(position, 256), 2 * entryMarks.length);
      entryMarks = Arrays.copyOf(entryMarks, length);
    }
    entryMark++;
    if (entryMark == Integer.MAX_VALUE) {
      Arrays.fill(entryMarks, 0);
      entryMark = 1;
    }
    return entryMark;
  }

  /**
   * Returns the marks of the entries, valid for the value the latest {@link #newEntryMark} returned
   * and for the entries before its position.
   *
   * @return the marks
   */
  public int[] entryMarks() {
    return entryMarks;
  }

  /**
   * Returns how many times entries were removed from the trail. While it stays the same, the
   * entries before any position stay the same too, so an explanation may keep what it computed for
   * a position.
   *
   * @return the number of backtracks that removed entries
   */
  public int epoch() {
    return epoch;
  }

  /**
   * Returns the number of entries.
   *
   * @return the trail size
   */
  public int size() {
    return size;
  }

  /**
   * Returns the variable of an entry.
   *
   * @param entry the entry
   * @return its variable
   */
  public IntVar variable(int entry) {
    return entryVar[entry];
  }

  /**
   * Returns the kind of an entry's atom: {@link #GE}, {@link #LE} or {@link #NE}.
   *
   * @param entry the entry
   * @return its kind
   */
  public int kind(int entry) {
    return kind[entry];
  }

  /**
   * Returns the smallest value an entry's atom removes, within its variable's root bounds: the root
   * minimum for {@link #GE}, the atom's value + 1 for {@link #LE} and the value for {@link #NE}.
   *
   * @param entry the entry
   * @return the smallest removed value
   */
  public int removedMin(int entry) {
    return switch (kind[entry]) {
      case GE -> rootDomain(variable(entry)).min();
      case LE -> value[entry] + 1;
      default -> value[entry];
    };
  }

  /**
   * Returns the largest value an entry's atom removes, within its variable's root bounds: the
   * atom's value - 1 for {@link #GE}, the root maximum for {@link #LE} and the value for {@link
   * #NE}.
   *
   * @param entry the entry
   * @return the largest removed value
   */
  public int removedMax(int entry) {
    return switch (kind[entry]) {
      case GE -> value[entry] - 1;
      case LE -> rootDomain(variable(entry)).max();
      default -> value[entry];
    };
  }

  /**
   * Returns the value of an entry's atom.
   *
   * @param entry the entry
   * @return its value
   */
  public int value(int entry) {
    return value[entry];
  }

  /**
   * Returns the store level at which an entry was recorded.
   *
   * @param entry the entry
   * @return its level
   */
  public int level(int entry) {
    return level[entry];
  }

  /**
   * Returns the constraint that was propagating when an entry was recorded.
   *
   * @param entry the entry
   * @return the constraint, or null outside propagation (a decision, or a change made by search)
   */
  public Constraint reason(int entry) {
    return reason[entry];
  }

  /**
   * Returns a variable's last entry before a trail position. With {@link #previousEntry} it walks
   * the variable's entries from the latest to the earliest.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return the entry, or -1 when the variable has none before the position
   */
  public int lastEntry(IntVar x, int position) {
    return lastBefore(x, position);
  }

  /**
   * Returns the entry that removed a value of a variable before a trail position, looked up in the
   * index of removed values rather than by walking the variable's entries.
   *
   * @param x the variable
   * @param v the value
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return the value's {@link #NE} entry, or -1 when it has none before the position
   */
  public int notEqualEntry(IntVar x, int v, int position) {
    int f = removals.get(slot(x), v);
    return f < position ? f : -1;
  }

  /**
   * Returns the entry of the same variable recorded before an entry.
   *
   * @param entry the entry
   * @return the variable's previous entry, or -1 when there is none
   */
  public int previousEntry(int entry) {
    return previous[entry];
  }

  private int lastBefore(IntVar x, int position) {
    int i = id(x);
    if (i >= last.length) {
      return -1;
    }
    int e = last[i];
    while (e >= position) {
      e = previous[e];
    }
    return e;
  }

  // the earliest k bound entry before the position whose value is beyond v (above it for GE, below
  // it for LE), by binary search over the variable's bound entries, whose values only tighten; -1
  // when there is none
  private int firstBeyond(IntVar x, int v, int position, int k) {
    int b = 2 * id(x) + k;
    if (b >= numBounds.length) {
      return -1;
    }
    int[] list = bounds[b];
    int lo = 0;
    int hi = numBounds[b] - 1;
    while (lo <= hi) {
      int mid = (lo + hi) >>> 1;
      if (list[mid] < position) {
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    // list[0..hi] are before the position; find the first whose value is beyond v
    int end = hi;
    lo = 0;
    while (lo <= hi) {
      int mid = (lo + hi) >>> 1;
      int w = value[list[mid]];
      if (k == GE ? w > v : w < v) {
        hi = mid - 1;
      } else {
        lo = mid + 1;
      }
    }
    return lo <= end ? list[lo] : -1;
  }

  private int latest(IntVar x, int position, int k) {
    if (k != NE) {
      int b = 2 * id(x) + k;
      if (b >= numBounds.length) {
        return -1;
      }
      return latestBound(b, position);
    }
    int i = id(x);
    int h = holeBefore(i, position);
    return h >= 0 ? holes[i][h] : -1;
  }

  // the last entry of bound list b (2 * id + GE or LE) before the position, or -1
  private int latestBound(int b, int position) {
    // the last of the variable's k entries before the position
    int[] list = bounds[b];
    int hi = numBounds[b] - 1;
    if (hi < 0 || list[hi] < position) {
      // no entry, or none at or after the position: the common case of a reason built at the
      // end of the trail, or of a variable that changed little since
      return hi >= 0 ? list[hi] : -1;
    }
    int lo = 0;
    hi--;
    while (lo <= hi) {
      int mid = (lo + hi) >>> 1;
      if (list[mid] < position) {
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    return hi >= 0 ? list[hi] : -1;
  }

  /**
   * Returns a variable's domain when the trail started recording it: the facts its atoms are
   * relative to.
   *
   * @param x the variable
   * @return its initial domain, which must not be changed
   */
  public IntDomain rootDomain(IntVar x) {
    return rootOf(x);
  }

  /**
   * Adds to {@code out} the entry of a variable's lower bound just before trail position {@code
   * position}, unless that bound is the initial one.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entry is added
   */
  public void addLowerBound(IntVar x, int position, EntryList out) {
    int e = latest(x, position, GE);
    if (e >= 0) {
      out.add(e);
    }
  }

  /**
   * Adds to {@code out} the entry of a variable's upper bound just before trail position {@code
   * position}, unless that bound is the initial one.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entry is added
   */
  public void addUpperBound(IntVar x, int position, EntryList out) {
    int e = latest(x, position, LE);
    if (e >= 0) {
      out.add(e);
    }
  }

  /**
   * Adds to {@code out} the earliest entry of a variable's bound before trail position {@code
   * position} that still reaches {@code limit} (a lower bound of at least it, or an upper bound of
   * at most it), unless the initial bound already does: the weakest atom on the trail that serves.
   * Explanations weaken bounds this way where the propagation leaves slack (lifting).
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param lower whether it is the lower bound, else the upper bound
   * @param limit the weakest bound that serves; the bound just before the position reaches it
   * @param out where the entry is added
   * @return the bound added, or the initial bound
   */
  public int addBoundReaching(IntVar x, int position, boolean lower, long limit, EntryList out) {
    int e = latest(x, position, lower ? GE : LE);
    return addWeakest(x, e, lower, limit, out);
  }

  /**
   * Adds to {@code out} the earliest entry of a variable's bound before trail position {@code
   * position} that is at most {@code room} weaker than the bound just before it, as {@link
   * #addBoundReaching} does with the limit that far from the current bound.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param lower whether it is the lower bound, else the upper bound
   * @param room how much weaker the cited bound may be, at least 0
   * @param out where the entry is added
   * @return how much weaker the cited bound (or the initial one) is than the current bound
   */
  public long addBoundWithin(IntVar x, int position, boolean lower, long room, EntryList out) {
    int e = latest(x, position, lower ? GE : LE);
    int now = e >= 0 ? value[e] : lower ? rootOf(x).min() : rootOf(x).max();
    int used = addWeakest(x, e, lower, lower ? now - room : now + room, out);
    return Math.abs((long) now - used);
  }

  // lifted reasons: bounds weakened as far as the propagation allows, unless -Djacop.lcg.lift=false
  private static final boolean LIFTING = !"false".equals(System.getProperty("jacop.lcg.lift"));

  // whether reasons are lifted, so an explanation may leave out a bound the slack covers
  static boolean lifting() {
    return LIFTING;
  }

  // adds the earliest entry of e's kind, from e back, that still reaches limit; e < 0 for none
  private int addWeakest(IntVar x, int e, boolean lower, long limit, EntryList out) {
    int rootBound = lower ? rootOf(x).min() : rootOf(x).max();
    if (e < 0) {
      return rootBound;
    }
    if (!LIFTING) {
      out.add(e);
      return value[e];
    }
    if (lower ? rootBound >= limit : rootBound <= limit) {
      return rootBound;
    }
    e = earliestReaching(2 * id(x) + kind[e], e, lower, limit);
    if (weakerBounds == null) {
      out.add(e);
      return value[e];
    }
    int w = weakerBounds.weakest(x, lower, value[e], limit);
    out.addLifted(e, Math.abs(value[e] - w));
    return w;
  }

  // the earliest entry of bound list b up to entry e (which is in it) whose bound still reaches
  // limit: the bounds of a list only tighten, so two binary searches replace a walk along the
  // variable's chain (a third of nmseq's run time under LCG went to that walk)
  private int earliestReaching(int b, int e, boolean lower, long limit) {
    int[] list = bounds[b];
    int lo = 0;
    int hi = numBounds[b] - 1;
    while (lo < hi) {
      int mid = (lo + hi + 1) >>> 1;
      if (list[mid] <= e) {
        lo = mid;
      } else {
        hi = mid - 1;
      }
    }
    // list[lo] == e; find the first k in [0, lo] with value[list[k]] reaching limit
    hi = lo;
    lo = 0;
    while (lo < hi) {
      int mid = (lo + hi) >>> 1;
      int v = value[list[mid]];
      if (lower ? v >= limit : v <= limit) {
        hi = mid;
      } else {
        lo = mid + 1;
      }
    }
    return list[lo];
  }

  /** Bounds weaker than a trail atom that the solver can cite (see {@link #setWeakerBounds}). */
  @FunctionalInterface
  public interface WeakerBounds {

    /**
     * Returns the weakest bound of a variable between a limit and an atom's bound that the solver
     * can cite in the reason it is building, or the atom's bound.
     *
     * @param x the variable
     * @param lower whether it is a lower bound, else an upper bound
     * @param value the atom's bound
     * @param limit the weakest bound that serves
     * @return a bound from the limit to the value, the value when there is none weaker
     */
    int weakest(IntVar x, boolean lower, int value, long limit);
  }

  private WeakerBounds weakerBounds;

  /**
   * Lets lifted explanations cite bounds that are not on the trail: a reason built with {@link
   * #addBoundReaching} or {@link #addBoundWithin} then holds with the weaker bound, which the entry
   * list gives as the entry's slack.
   *
   * @param bounds the bounds the solver can cite, or null for trail atoms only
   */
  public void setWeakerBounds(WeakerBounds bounds) {
    weakerBounds = bounds;
  }

  /**
   * Returns the entry of a variable's lower or upper bound just before a trail position, found by a
   * binary search among its bound entries, without walking its other entries.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param lower true for the lower bound, false for the upper one
   * @return the entry, or -1 when the bound is the initial one
   */
  public int boundEntry(IntVar x, int position, boolean lower) {
    return latest(x, position, lower ? GE : LE);
  }

  /**
   * Returns the bound an entry of {@link #boundEntry} gives.
   *
   * @param x the variable
   * @param e the entry, or -1 for the initial bound
   * @param lower whether it is the lower bound
   * @return the bound
   */
  int boundValue(IntVar x, int e, boolean lower) {
    if (e >= 0) {
      return value[e];
    }
    IntDomain r = rootOf(x);
    return lower ? r.min() : r.max();
  }

  /**
   * Does what {@link #addBoundWithin(IntVar, int, boolean, long, EntryList)} does for the bound
   * entry {@link #boundEntry} found.
   *
   * @param x the variable
   * @param e the entry of its bound, or -1 for the initial bound
   * @param lower whether the lower bound is added
   * @param room how far the bound may be weakened
   * @param out where the entry is added
   * @return how far the bound added is from the bound of e
   */
  long addEntryWithin(IntVar x, int e, boolean lower, long room, EntryList out) {
    int now = boundValue(x, e, lower);
    int used = addWeakest(x, e, lower, lower ? now - room : now + room, out);
    return Math.abs((long) now - used);
  }

  /**
   * Returns a variable's minimum just before a trail position.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return its minimum then
   */
  public int minBefore(IntVar x, int position) {
    int i = slot(x);
    int e = latestBound(2 * i + GE, position);
    return e >= 0 ? value[e] : root[i].min();
  }

  /**
   * Returns a variable's maximum just before a trail position.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return its maximum then
   */
  public int maxBefore(IntVar x, int position) {
    int i = slot(x);
    int e = latestBound(2 * i + LE, position);
    return e >= 0 ? value[e] : root[i].max();
  }

  /**
   * Returns the earliest entry whose atom gives {@code x >= v} just before a trail position: the
   * weakest {@code >=} atom recorded for x that implies the bound, so a reason built on it is as
   * general and as early as it can be with the atoms on the trail.
   *
   * @param x the variable
   * @param v the bound
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return the entry, -1 when the initial domain gives the bound, or {@link Integer#MAX_VALUE}
   *     when x could be below v then
   */
  public int earliestLowerBound(IntVar x, long v, int position) {
    return earliest(x, v, position, GE);
  }

  /**
   * Returns the earliest entry whose atom gives {@code x <= v} just before a trail position: the
   * weakest {@code <=} atom recorded for x that implies the bound.
   *
   * @param x the variable
   * @param v the bound
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @return the entry, -1 when the initial domain gives the bound, or {@link Integer#MAX_VALUE}
   *     when x could be above v then
   */
  public int earliestUpperBound(IntVar x, long v, int position) {
    return earliest(x, v, position, LE);
  }

  // the bounds of one kind only tighten along a variable's chain
  private int earliest(IntVar x, long v, int position, int k) {
    IntDomain d = rootOf(x);
    if (k == GE ? d.min() >= v : d.max() <= v) {
      return -1;
    }
    int e = latest(x, position, k);
    if (e < 0 || (k == GE ? value[e] < v : value[e] > v)) {
      return Integer.MAX_VALUE;
    }
    return earliestReaching(2 * id(x) + k, e, k == GE, v);
  }

  /**
   * Tells whether a value was out of a variable's domain just before a trail position, and if so
   * adds to {@code out} the entry that removed it (none when the value was never in the domain
   * recording started from).
   *
   * @param x the variable
   * @param v the value
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entry is added
   * @return true when v was not in the domain
   */
  public boolean excludedBefore(IntVar x, int v, int position, EntryList out) {
    int i = slot(x);
    if (!root[i].contains(v)) {
      return true;
    }
    int f = removals.get(i, v);
    int removal = f < position ? f : -1;
    int g = latest(x, position, GE);
    int l = latest(x, position, LE);
    if (LIFTING) {
      // the earliest entry before the position that removes v: the value's NE entry, or the
      // weakest bound of either kind that is beyond v, since a later bound only tightens it
      int earliestGe = g >= 0 && value[g] > v ? firstBeyond(x, v, position, GE) : -1;
      int earliestLe = l >= 0 && value[l] < v ? firstBeyond(x, v, position, LE) : -1;
      int found = removal;
      if (earliestGe >= 0 && (found < 0 || earliestGe < found)) {
        found = earliestGe;
      }
      if (earliestLe >= 0 && (found < 0 || earliestLe < found)) {
        found = earliestLe;
      }
      if (found < 0) {
        return false;
      }
      out.add(found);
      return true;
    }
    // the latest entry before the position that removes v: the value's NE entry, or the last bound
    // of either kind, which removes v when any bound of its kind before it does
    int found = removal;
    if (g > found && value[g] > v) {
      found = g;
    }
    if (l > found && value[l] < v) {
      found = l;
    }
    if (found < 0) {
      return false;
    }
    out.add(found);
    return true;
  }

  /**
   * As {@link #excludedBefore}, but a bound entry that removed the value is added with {@link
   * EntryList#addExcludedValue}, so that the solver may cite {@code x != v} in its place: for a
   * reason that needs only the value out, such as "v is in no earlier variable" of value
   * precedence, a clause with {@code x != v} also covers the branches where x takes another value.
   *
   * @param x the variable
   * @param v the value
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entry is added
   * @return true when v was not in the domain
   */
  public boolean excludedValueBefore(IntVar x, int v, int position, EntryList out) {
    int mark = out.size();
    if (!excludedBefore(x, v, position, out)) {
      return false;
    }
    if (out.size() > mark && kind[out.get(mark)] != NE) {
      int e = out.get(mark);
      out.truncate(mark);
      out.addExcludedValue(e, v);
    }
    return true;
  }

  /**
   * Returns the weakest bound a bound entry implies together with the holes of its variable
   * recorded before it: the entry's value moved back over the removed values next to it, down to
   * (not onto) the bound before it. A propagator that computed a bound and moved the domain past
   * the holes beyond it can explain this bound and add {@link #addSkippedHoles} with it.
   *
   * @param entry a {@link #GE} or {@link #LE} entry
   * @return the bound
   */
  public int skippedBound(int entry) {
    IntVar x = entryVar[entry];
    int v = value[entry];
    EntryList scratch = new EntryList();
    IntDomain rootDomain = rootOf(x);
    if (kind[entry] == GE) {
      int localPrevious = minBefore(x, entry);
      while (v - 1 > localPrevious && excludedBefore(x, v - 1, entry, scratch)) {
        v = belowRootHole(rootDomain, v - 1, localPrevious);
      }
    } else {
      int localPrevious = maxBefore(x, entry);
      while (v + 1 < localPrevious && excludedBefore(x, v + 1, entry, scratch)) {
        v = aboveRootHole(rootDomain, v + 1, localPrevious);
      }
    }
    return v;
  }

  // the least value u >= v, above floor, such that the values u..v are not in the root domain
  // (v itself when it is in it): a step down onto v moves on over the hole of the root domain below
  private static int belowRootHole(IntDomain rootDomain, int v, int floor) {
    if (rootDomain.contains(v)) {
      return v;
    }
    int previous = rootDomain.previousValue(v);
    return previous < v ? Math.max(previous + 1, floor + 1) : floor + 1;
  }

  // the greatest value u <= v, below ceiling, such that the values v..u are not in the root
  // domain (v itself when it is in it)
  private static int aboveRootHole(IntDomain rootDomain, int v, int ceiling) {
    if (rootDomain.contains(v)) {
      return v;
    }
    int next = rootDomain.nextValue(v);
    return next > v ? Math.min(next - 1, ceiling - 1) : ceiling - 1;
  }

  /**
   * Adds to {@code out} the {@code !=} atoms that a bound entry skipped: the holes of its variable,
   * recorded before it, between the bound a propagator computed and the bound the domain moved to.
   * A propagator that prunes a bound by {@code inMin} or {@code inMax} implies only the computed
   * bound, so its explanation adds these to reach the recorded one.
   *
   * @param entry a {@link #GE} or {@link #LE} entry
   * @param bound the bound the propagator computed: at most the value of a {@link #GE} entry, at
   *     least the value of a {@link #LE} entry; when it is not known, {@link Integer#MIN_VALUE} or
   *     {@link Integer#MAX_VALUE} adds the holes next to the recorded bound, up to the value
   *     nearest to it that was still in the domain: the entry removed that value, so the computed
   *     bound was past it
   * @param out where the entries are added
   */
  public void addSkippedHoles(int entry, int bound, EntryList out) {
    int v = value[entry];
    boolean ge = kind[entry] == GE;
    if (bound == (ge ? Integer.MIN_VALUE : Integer.MAX_VALUE)) {
      // the holes are inside the bounds before the entry, so each is a != entry of its own
      int lo = minBefore(entryVar[entry], entry);
      int hi = maxBefore(entryVar[entry], entry);
      // the values the variable never had need no atom, so the steps jump over the root's holes
      IntDomain rootDomain = rootOf(entryVar[entry]);
      for (int u = ge ? v - 1 : v + 1; u > lo && u < hi; ) {
        if (!excludedBefore(entryVar[entry], u, entry, out)) {
          return;
        }
        u = ge ? belowRootHole(rootDomain, u, lo) - 1 : aboveRootHole(rootDomain, u, hi) + 1;
      }
      return;
    }
    int i = id(entryVar[entry]);
    for (int k = holeBefore(i, entry); k >= 0; k--) {
      int f = holes[i][k];
      if (ge ? value[f] >= bound && value[f] < v : value[f] <= bound && value[f] > v) {
        out.add(f);
      }
    }
  }

  /**
   * Adds to {@code out} the entries that describe a variable's domain just before trail position
   * {@code position}: its strongest {@code >=} and {@code <=} atoms and its {@code !=} atoms inside
   * those bounds. Each such entry is the latest of its atom.
   *
   * @param x the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entries are added
   */
  public void atomsBefore(IntVar x, int position, EntryList out) {
    int ge = latest(x, position, GE);
    int le = latest(x, position, LE);
    int lo = ge >= 0 ? value[ge] : Integer.MIN_VALUE;
    int hi = le >= 0 ? value[le] : Integer.MAX_VALUE;
    if (ge >= 0) {
      out.add(ge);
    }
    if (le >= 0) {
      out.add(le);
    }
    int i = id(x);
    for (int k = holeBefore(i, position); k >= 0; k--) {
      int f = holes[i][k];
      if (value[f] > lo && value[f] < hi) {
        out.add(f);
      }
    }
  }

  // the index in holes[i] of the variable's last NE entry before the position, or -1; holes[i] is
  // in trail order, so a binary search finds it
  private int holeBefore(int i, int position) {
    if (i >= numHoles.length) {
      return -1;
    }
    int[] list = holes[i];
    int hi = numHoles[i] - 1;
    if (hi < 0 || list[hi] < position) {
      return hi;
    }
    int lo = 0;
    while (lo < hi) {
      int mid = (lo + hi) >>> 1;
      if (list[mid] < position) {
        lo = mid + 1;
      } else {
        hi = mid;
      }
    }
    return lo - 1;
  }

  /**
   * Adds to {@code out} the reason of an entry: the constraint's own explanation when it is {@link
   * Explainable} and gives one, otherwise the generic reason.
   *
   * @param entry the entry, which must have a constraint as reason
   * @param out where the entries are added
   * @return true when the constraint explained it, false for the generic reason
   */
  public boolean explain(int entry, EntryList out) {
    int mark = out.size();
    replayed = false;
    if (!RucopTrace.REPLAY_ONLY
        && reason[entry] instanceof Explainable c
        && c.explain(this, entry, out)) {
      return true;
    }
    out.truncate(mark);
    if (replay(reason[entry], entry, out)) {
      return true;
    }
    out.truncate(mark);
    genericReason(entry, out);
    return false;
  }

  /**
   * Whether the last {@link #explain} or {@link #explainFailure} that gave an explanation of the
   * constraint's own found it by replaying the constraint ({@link ReplayExplanation}) rather than
   * by the constraint's explanation.
   *
   * @return true for a replayed explanation
   */
  public boolean replayed() {
    return replayed;
  }

  private boolean replayed;

  // the replay of each constraint asked for one, or null when it cannot be replayed
  private final Map<Constraint, ReplayExplanation> replays = new IdentityHashMap<>();

  private boolean replay(Constraint c, int entry, EntryList out) {
    if (!ReplayExplanation.ENABLED || c == null) {
      return false;
    }
    ReplayExplanation r = replays.computeIfAbsent(c, k -> ReplayExplanation.of(this, k));
    replayed = r != null && r.explain(entry, out);
    return replayed;
  }

  /**
   * Adds to {@code out} the reason of a failure of a constraint now: its own explanation when it is
   * {@link Explainable} and gives one, otherwise the atoms of all its variables.
   *
   * @param failed the constraint that failed
   * @param out where the entries are added
   * @return true when the constraint explained it, false for the generic reason
   */
  public boolean explainFailure(Constraint failed, EntryList out) {
    int mark = out.size();
    replayed = false;
    if (!RucopTrace.REPLAY_ONLY && failed instanceof Explainable c && c.explainFailure(this, out)) {
      return true;
    }
    out.truncate(mark);
    if (replay(failed, -1, out)) {
      return true;
    }
    out.truncate(mark);
    for (Var v : failed.arguments()) {
      atomsBefore(v, size, out);
    }
    return false;
  }

  /**
   * Adds to {@code out} the generic reason of an entry: the atoms of every variable of its
   * constraint just before it. It is valid for any propagator whose pruning depends only on the
   * current domains of its variables.
   *
   * @param entry the entry, which must have a constraint as reason
   * @param out where the entries are added
   */
  public void genericReason(int entry, EntryList out) {
    Constraint c = reason[entry];
    for (Var v : c.arguments()) {
      atomsBefore(v, entry, out);
    }
  }

  /**
   * Adds to {@code out} the entries that describe a variable's domain just before a trail position:
   * those of an integer variable, or of the integer variables mirroring a {@link Mirrored} one.
   * Other variables have none.
   *
   * @param v the variable
   * @param position the trail position (an entry index, or {@link #size()} for now)
   * @param out where the entries are added
   */
  public void atomsBefore(Var v, int position, EntryList out) {
    if (v instanceof IntVar x) {
      atomsBefore(x, position, out);
    } else if (v instanceof Mirrored m && m.mirror() != null) {
      for (IntVar x : m.mirror()) {
        atomsBefore(x, position, out);
      }
    }
  }

  /**
   * Returns a readable form of an entry's atom.
   *
   * @param entry the entry
   * @return for example {@code [x >= 3]}
   */
  public String atomString(int entry) {
    String op =
        switch (kind[entry]) {
          case GE -> ">=";
          case LE -> "<=";
          default -> "!=";
        };
    return "[" + entryVar[entry].id() + " " + op + " " + value[entry] + "]";
  }

  // prints the atom about to be added, with the class of its reason
  private void traceAtom(IntVar x, int k, int v) {
    String relation = k == GE ? ">=" : k == LE ? "<=" : "!=";
    String by = reason[size] == null ? "-" : reason[size].getClass().getSimpleName();
    RucopTrace.line("%% ATOM " + x.id() + " " + relation + " " + v + " " + store.level + " " + by);
  }
}
