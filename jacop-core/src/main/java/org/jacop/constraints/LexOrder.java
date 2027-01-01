/*
 * LexOrder.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2010 Krzysztof Kuchcinski and Radoslaw Szymanek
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

package org.jacop.constraints;

import java.util.Arrays;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.RemoveLevelLate;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.TimeStampInt;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;
import org.jacop.util.VarIntMap;

/**
 * It constructs a LexOrder (lexicographical order) constraint.
 *
 * <p>The algorithm is based on paper
 *
 * <p>"Propagation algorithms for lexicographic ordering constraints" by Alan M. Frisch, Brahim
 * Hnich, Zeynep Kiziltan, Ian Miguel, and Toby Walsh , Artificial Intelligence 170 (2006) 803-834.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class LexOrder extends Constraint
    implements UsesQueueVariable,
        SatisfiedPresent,
        RemoveLevelLate,
        Copyable<LexOrder>,
        Explainable,
        PbEncodable {

  static final boolean DEBUG = false;
  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** Two vectors that have to be lexicographically ordered. */
  private final IntVar[] x;

  private final IntVar[] y;

  /** The vectors as given, for toString and copy. */
  private final IntVar[] listX;

  private final IntVar[] listY;

  private final boolean originalLexLt;

  /** Size of the longest vector. */
  final int n;

  /** The longest vectors whose positions are found by comparing the variables, not by the map. */
  private static final int SCAN_MAX = 16;

  /** The slot in {@link #positionsOf} of each variable. */
  final VarIntMap varToIndex = new VarIntMap();

  /** For each variable slot, its positions in x followed by its positions in y. */
  int[][] positionsOf = new int[8][];

  /** Lex enforcing "{@literal <}" relationship (true). */
  private boolean lexLt;

  boolean satisfied;

  /** One-time work of the first consistency call. */
  InitOnce init = new InitOnce();

  /** Positions queued for the next round, in the order they were first queued. */
  private int[] indexQueue;

  private int indexQueueSize;

  /** Whether a position is in indexQueue. */
  private boolean[] queued;

  /** Positions of the round being processed. */
  private int[] round;

  private Store store;
  private TimeStampInt alpha;
  private TimeStampInt beta;
  private int alphaValue;
  private int betaValue;

  /**
   * It creates a lexicographical order for vectors x and y,.
   *
   * <p>vectors x and y does not need to be of the same size. boolean lt defines if we require
   * strict order, Lex_{{@literal <}} (lt = true) or Lex_{{@literal =<}} (lt = false).
   *
   * @param x first vector constrained by LexOrder constraint.
   * @param y second vector constrained by LexOrder constraint.
   */
  public LexOrder(IntVar[] x, IntVar[] y) {

    this(x, y, true);

    numberId = idNumber.incrementAndGet();
  }

  /**
   * It creates a lexicographical order constraint for vectors x and y with the specified ordering.
   *
   * @param x first vector constrained by LexOrder constraint.
   * @param y second vector constrained by LexOrder constraint.
   * @param lt if true, strict less-than ordering is enforced; otherwise, less-than-or-equal.
   */
  public LexOrder(IntVar[] x, IntVar[] y, boolean lt) {

    checkInputForNullness(new String[] {"x", "y"}, x, y);

    queueIndex = 2;
    numberId = idNumber.incrementAndGet();

    lexLt = lt;
    originalLexLt = lt;

    this.listX = Arrays.copyOf(x, x.length);
    this.listY = Arrays.copyOf(y, y.length);
    setScope(Stream.concat(Arrays.stream(x), Arrays.stream(y)));

    // a position holding one variable in both vectors is always equal, so the order is that of
    // the vectors without it; kept, forcing x[i] < y[i] on it moved its bounds one value per call
    int shared = 0;
    for (int i = 0; i < Math.min(x.length, y.length); i++) {
      if (x[i] == y[i]) {
        shared++;
      }
    }
    if (shared == 0) {
      x = listX;
      y = listY;
    } else {
      IntVar[] rx = new IntVar[x.length - shared];
      IntVar[] ry = new IntVar[y.length - shared];
      int k = 0;
      for (int i = 0; i < x.length; i++) {
        if (i >= y.length || x[i] != y[i]) {
          rx[k++] = x[i];
        }
      }
      k = 0;
      for (int i = 0; i < y.length; i++) {
        if (i >= x.length || x[i] != y[i]) {
          ry[k++] = y[i];
        }
      }
      x = rx;
      y = ry;
    }
    this.x = x;
    this.y = y;

    n = Math.min(x.length, y.length);

    // special cases; mostly on different sizes of vectors
    if (x.length > 0 && y.length == 0) {
      lexLt =
          true; // changing relation to "<" to generate non-satisfiablity; empty is not greater than
      // any non-empty vector
    }
    if (x.length == 0 && y.length > 0) {
      lexLt = false; // changing relation to "<=" to generate always satisfiablity; empty vector is
      // always smaller
    }
    if (x.length > 1 && y.length >= 1 && x.length > y.length) {
      lexLt = true; // changing relation to "<" to generate correct pruning; x is longer therefore y
      // must be always lexicographically greater
    }
    if (x.length >= 1 && y.length > 1 && x.length < y.length) {
      lexLt = false; // changing relation to "<=" to generate correct pruning;
      // x is shorter therefore y must be always lexicographically greater or equal

    }
  }

  @Override
  public void impose(Store store) {

    this.store = store;
    // a second imposition starts as the first, from its first consistency call
    init = new InitOnce();

    alpha = new TimeStampInt(store, 0);
    beta = new TimeStampInt(store, 0);

    if (varToIndex.size() == 0) {
      // the positions of a second imposition are those of the first
      for (int i = 0; i < n; i++) {
        addPosition(x[i], i);
      }
      for (int i = 0; i < n; i++) {
        addPosition(y[i], i);
      }
    }

    indexQueue = new int[n];
    round = new int[n];
    queued = new boolean[n];
    indexQueueSize = 0;

    store.registerRemoveLevelLateListener(this);

    super.impose(store);
  }

  private void addPosition(IntVar v, int i) {
    int slot = varToIndex.get(v);
    if (slot == VarIntMap.ABSENT) {
      slot = varToIndex.size();
      varToIndex.put(v, slot);
      if (slot == positionsOf.length) {
        positionsOf = Arrays.copyOf(positionsOf, 2 * slot);
      }
      positionsOf[slot] = new int[] {i};
    } else {
      int[] positions = positionsOf[slot];
      int[] newPositions = Arrays.copyOf(positions, positions.length + 1);
      newPositions[positions.length] = i;
      positionsOf[slot] = newPositions;
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  public void consistency(Store store) {

    satisfied = false;

    if (init.begin(store)) {

      establishGacInit();
    }

    alphaValue = alpha.value();
    betaValue = beta.value();

    do {

      store.propagationHasOccurred = false;

      // positions queued while this round runs go to the next round, as with a fresh queue
      int[] current = indexQueue;
      int size = indexQueueSize;
      indexQueue = round;
      round = current;
      indexQueueSize = 0;
      for (int k = 0; k < size; k++) {
        queued[current[k]] = false;
      }

      for (int k = 0; k < size; k++) {
        int i = current[k];
        if (i < betaValue) {
          reestablishGac(i);
        }
      }

    } while (store.propagationHasOccurred);

    alpha.update(alphaValue);
    beta.update(betaValue);
  }

  @Override
  public boolean satisfied() {

    for (int i = 0; i < n; i++) {
      if (x[i].max() < y[i].min()) {
        return true;
      } else if (x[i].max() > y[i].min()) {
        return false;
      } else if (eqSingletons(x[i], y[i])) {
        if (lexLt) { // <
          return false;
        } else if (i == n - 1) { // <=
          return true;
        }
      } else {
        return false;
      }
    }

    return false;
  }

  @Override
  public void queueVariable(int level, Var v) {

    if (n <= SCAN_MAX) {
      // comparing a few references is cheaper than a map lookup on every change of a variable
      for (int i = 0; i < n; i++) {
        if ((x[i] == v || y[i] == v) && !queued[i]) {
          queued[i] = true;
          indexQueue[indexQueueSize++] = i;
        }
      }
      return;
    }
    int slot = varToIndex.get(v);
    if (slot != VarIntMap.ABSENT) {
      for (int i : positionsOf[slot]) {
        if (!queued[i]) {
          queued[i] = true;
          indexQueue[indexQueueSize++] = i;
        }
      }
    }
  }

  @Override
  public void removeLevelLate(int level) {

    for (int k = 0; k < indexQueueSize; k++) {
      queued[indexQueue[k]] = false;
    }
    indexQueueSize = 0;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder();
    result.append(id());
    result.append(" : LexOrder(");

    result.append("[");

    for (int i = 0; i < listX.length; i++) {
      result.append(listX[i]);
      if (i < listX.length - 1) {
        result.append(", ");
      }
    }

    result.append("], [");

    for (int i = 0; i < listY.length; i++) {
      result.append(listY[i]);
      if (i < listY.length - 1) {
        result.append(", ");
      }
    }
    if (originalLexLt) {
      result.append("], <");
    } else {
      result.append("], <=");
    }

    result.append(");");

    return result.toString();
  }

  /** Initializes generalized arc consistency by computing the initial alpha and beta bounds. */
  protected void establishGacInit() {

    satisfied = false;
    int a = findAlphaIndex();

    if (DEBUG) {
      log.debug("INIT entry: a = {}", a);
    }

    if (a == n) {
      handleAllEqualCase();
      return;
    }

    int b = computeInitialBeta(a);
    if (a >= b) {
      throw Store.failException; // fail
    }
    alpha.update(a);
    beta.update(b);
    alphaValue = a;
    betaValue = b;
    reestablishGac(a);

    if (DEBUG) {
      log.debug("INIT exit: a = {}, b = {}", a, b);
    }
  }

  private int findAlphaIndex() {
    int a = 0;
    while (a < n && eqSingletons(x[a], y[a])) {
      a++;
    }
    return a;
  }

  private void handleAllEqualCase() {
    if (!lexLt) {
      satisfied = true;
      removeConstraint();
    } else {
      throw Store.failException; // fail for lt
    }
  }

  private int computeInitialBeta(int a) {
    int i = a;
    int b = -1;
    while (i != n && x[i].min() <= y[i].max()) {
      if (x[i].min() == y[i].max()) {
        if (b == -1) {
          b = i;
        }
      } else {
        b = -1;
      }
      i++;
    }
    if (!lexLt) {
      if (i == n) {
        b = n + 1;
      } else if (b == -1) {
        b = i;
      }
    } else if (b == -1) {
      b = i;
    }
    return b;
  }

  void reestablishGac(int i) {

    int a = alphaValue;
    int b = betaValue;

    if (DEBUG) {
      log.debug("reestablishGac entry for {}, alpha = {}, beta = {}", i, a, b);
      log.debug("{}", this);
    }

    if (a > b || satisfied) {
      removeConstraint();
      return;
    }

    if (i == a && (i + 1) == b) {
      forceLt(i);
    }

    if (i == a && (i + 1) < b) {
      forceLe(i);
      if (eqSingletons(x[i], y[i])) {
        updateAlpha();
      }
    }

    if (a < i && i < b && ((i == (b - 1) && x[i].min() == y[i].max()) || x[i].min() > y[i].max())) {
      updateBeta(i - 1);
    }

    if (DEBUG) {
      log.debug("reestablishGac exit for {}, alpha = {}, beta = {}", i, a, b);
      log.debug("{}", this);
    }
  }

  /** Advances the alpha pointer past equal singleton pairs and re-establishes GAC. */
  public void updateAlpha() {

    int a = alphaValue + 1;
    int b = betaValue;

    if (DEBUG) {
      log.debug("updateAlpha entry: a = {}, b = {}", a, b);
    }

    if (a == n) {
      if (lexLt) {
        throw Store.failException; // fail
      } else {
        satisfied = true;
        removeConstraint();
        return;
      }
    }

    if (a == b) {
      throw Store.failException; // fail
    }
    if (!eqSingletons(x[a], y[a])) {
      alphaValue = a;
      reestablishGac(a);
    } else {
      alphaValue = a;
      updateAlpha();
    }

    if (DEBUG) {
      log.debug("updateAlfa exit: a = {}, b = {}", a, b);
    }
  }

  /**
   * Updates the beta bound by moving it backwards when domain changes invalidate the current bound.
   *
   * @param i the index at which to attempt setting the new beta value.
   */
  public void updateBeta(int i) {

    int a = alphaValue;
    int b = i + 1;
    betaValue = b;

    if (DEBUG) {
      log.debug("updateBeta entry: a = {}, b = {}", a, b);
    }

    if (a == b) {
      throw Store.failException; // fail
    }
    if (x[i].min() < y[i].max()) {
      if (i == a) {
        forceLt(i);
      }
    } else {
      updateBeta(i - 1);
    }

    if (DEBUG) {
      log.debug("updateBeta exit: a = {}, b = {}", a, b);
    }
  }

  private boolean eqSingletons(IntVar x, IntVar y) {
    return x.singleton() && y.singleton() && x.value() == y.value();
  }

  private void forceLt(int i) {

    x[i].domain.inMax(store.level, x[i], y[i].max() - 1);
    y[i].domain.inMin(store.level, y[i], x[i].min() + 1);
  }

  private void forceLe(int i) {

    x[i].domain.inMax(store.level, x[i], y[i].max());
    y[i].domain.inMin(store.level, y[i], x[i].min());
  }

  /*
   * Explanations for lazy clause generation, from bounds only. x[a] <= v holds when the positions
   * before a cannot have x[j] < y[j] (x[j] >= m >= y[j]) and y[a] <= v, or y[a] <= v + 1 and the
   * positions after a cannot make x smaller once x[a] = y[a]; y[a] >= v is the mirror image. A
   * failure is a run of positions with x[j] >= y[j] that ends in x[k] > y[k], or runs to the end
   * of a strict order.
   */

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    IntVar v = trail.variable(entry);
    int kind = trail.kind(entry);
    if (kind == AtomicTrail.NE) {
      return false;
    }
    int value = trail.skippedBound(entry);
    int mark = out.size();
    for (int a = 0; a < n; a++) {
      boolean onX = x[a] == v && kind == AtomicTrail.LE;
      boolean onY = y[a] == v && kind == AtomicTrail.GE;
      if (!onX && !onY) {
        continue;
      }
      if (prefixAtLeast(trail, entry, a, out)) {
        // the other variable of position a: y[a] <= value, or x[a] >= value
        IntVar other = onX ? y[a] : x[a];
        int bound = onX ? trail.maxBefore(other, entry) : trail.minBefore(other, entry);
        if (onX ? bound <= value : bound >= value) {
          trail.addBoundReaching(other, entry, !onX, value, out);
          trail.addSkippedHoles(entry, value, out);
          return true;
        }
        int strict = onX ? value + 1 : value - 1;
        if ((onX ? bound <= strict : bound >= strict) && suffixAtLeast(trail, entry, a + 1, out)) {
          trail.addBoundReaching(other, entry, !onX, strict, out);
          trail.addSkippedHoles(entry, value, out);
          return true;
        }
      }
      out.truncate(mark);
    }
    return false;
  }

  // x[j] >= m >= y[j] for every j < a, cited
  private boolean prefixAtLeast(AtomicTrail trail, int position, int a, EntryList out) {
    for (int j = 0; j < a; j++) {
      int m = trail.maxBefore(y[j], position);
      if (trail.minBefore(x[j], position) < m) {
        return false;
      }
      trail.addBoundReaching(x[j], position, true, m, out);
      trail.addBoundReaching(y[j], position, false, m, out);
    }
    return true;
  }

  // from position from on, x cannot be lexicographically smaller (or equal, for a strict order)
  private boolean suffixAtLeast(AtomicTrail trail, int position, int from, EntryList out) {
    for (int k = from; k < n; k++) {
      int lx = trail.minBefore(x[k], position);
      int m = trail.maxBefore(y[k], position);
      if (lx < m) {
        return false;
      }
      trail.addBoundReaching(x[k], position, true, lx > m ? m + 1L : m, out);
      trail.addBoundReaching(y[k], position, false, m, out);
      if (lx > m) {
        return true;
      }
    }
    return lexLt;
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return suffixAtLeast(trail, trail.size(), 0, out);
  }

  /**
   * States the order by a literal per position that the positions before it are equal, defined both
   * ways: under it x[i] <= y[i], and with x[i] >= m >= y[i] for some m the next one holds; for a
   * strict order the last one does not hold.
   */
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != LexOrder.class) {
      return false;
    }
    String prefix = "1";
    for (int i = 0; i < n; i++) {
      IntVar[] pair = {x[i], y[i]};
      model.guarded(prefix, new LinearForm(pair, new long[] {1, -1}, 0, LinearForm.LE));
      String next = model.auxiliary();
      model.clause(PbModel.not(next), prefix);
      model.guarded(next, new LinearForm(pair, new long[] {1, -1}, 0, LinearForm.GE));
      int lo = Math.max(model.domain(x[i]).min(), model.domain(y[i]).min());
      int hi = Math.min(model.domain(x[i]).max(), model.domain(y[i]).max());
      for (long mLong = lo; mLong <= hi; mLong++) {
        int m = (int) mLong;
        String above = m >= model.domain(y[i]).max() ? "0" : model.atLeast(y[i], m + 1);
        model.clause(PbModel.not(prefix), PbModel.not(model.atLeast(x[i], m)), above, next);
      }
      prefix = next;
    }
    if (lexLt) {
      model.clause(PbModel.not(prefix));
    }
    return true;
  }

  @Override
  public LexOrder copy(VarMap map) {
    return new LexOrder(map.get(listX), map.get(listY), originalLexLt);
  }
}
