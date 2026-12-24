/*
 * ElementVariable.java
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

package org.jacop.constraints;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Random;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.Simplifiable;
import org.jacop.api.Stateful;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.ElementVariableExplanation;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * ElementVariable constraint defines a relation list[index - indexOffset] = value.
 *
 * <p>The first element of the list corresponds to index - indexOffset = 1. By default indexOffset
 * is equal 0 so first value within a list corresponds to index equal 1.
 *
 * <p>If index has a domain from 0 to list.length-1 then indexOffset has to be equal -1 to make
 * addressing of list array starting from 1.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class ElementVariable extends AbstractElement
    implements Simplifiable,
        UsesQueueVariable,
        SatisfiedPresent,
        Stateful,
        Copyable<ElementVariable>,
        Explainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies variable value within an element constraint list[index - indexOffset] = value. */
  private final IntVar value;

  /**
   * It specifies list of variables within an element constraint list[index - indexOffset] = value.
   * The list is addressed by positive integers ({@code >=1}) if indexOffset is equal to 0.
   */
  private final IntVar[] list;

  final IntDomain indexRange;
  final LinkedHashSet<IntVar> variableQueue = new LinkedHashSet<>();
  final Map<IntVar, Integer> mapping = Var.createEmptyPositioning();
  final Map<IntVar, List<Integer>> duplicates = Var.createEmptyPositioning();
  // a fixed seed keeps propagation, and so the search tree, the same on every run
  final Random generator = new Random(2); // NOSONAR not used for security
  boolean indexHasChanged;
  // For each variable from the list it specifies the values it supports
  IntDomain[] supports;
  private boolean valueHasChanged;

  // sets of supports up to this size move value by value, larger ones by domain operations
  static final int ENUMERATED_SUPPORTS = 64;

  /**
   * It constructs an element constraint.
   *
   * @param index variable index
   * @param list list of variables from which an index-th element is taken
   * @param value a value of the index-th element from list
   * @param indexOffset shift applied to index variable.
   */
  public ElementVariable(IntVar index, IntVar[] list, IntVar value, int indexOffset) {

    super(index, indexOffset);
    checkInputForNullness(new String[] {"index", "value"}, new Object[] {index, value});
    checkInputForNullness("list", list);

    queueIndex = 2;

    this.numberId = idNumber.incrementAndGet();
    this.value = value;
    this.list = Arrays.copyOf(list, list.length);
    // the positions whose index value passes Integer.MAX_VALUE cannot be taken
    int addressable = addressablePositions();
    this.indexRange =
        addressable == 0
            ? new IntervalDomain()
            : new IntervalDomain(1 + this.indexOffset, addressable + this.indexOffset);

    setScope(Stream.concat(Stream.of(index), Stream.concat(Arrays.stream(list), Stream.of(value))));
  }

  /**
   * It constructs an element constraint.
   *
   * @param index variable index
   * @param list list of variables from which an index-th element is taken
   * @param value a value of the index-th element from list
   */
  public ElementVariable(IntVar index, List<? extends IntVar> list, IntVar value) {
    this(index, list.toArray(new IntVar[0]), value, 0);
  }

  /**
   * It constructs an element constraint.
   *
   * @param index variable index
   * @param list list of variables from which an index-th element is taken
   * @param value a value of the index-th element from list
   * @param indexOffset shift applied to index variable.
   */
  public ElementVariable(IntVar index, List<? extends IntVar> list, IntVar value, int indexOffset) {
    this(index, list.toArray(new IntVar[0]), value, indexOffset);
  }

  /**
   * It constructs an element constraint.
   *
   * @param index variable index
   * @param list list of variables from which an index-th element is taken
   * @param value a value of the index-th element from list
   */
  public ElementVariable(IntVar index, IntVar[] list, IntVar value) {
    this(index, list, value, 0);
  }

  @Override
  protected int listLength() {
    return list.length;
  }

  @Override
  public void removeLevel(int level) {
    indexHasChanged = false;
    valueHasChanged = false;
    variableQueue.clear();
  }

  @Override
  public void consistency(Store store) {

    if (index.singleton()) {
      if (init.begin(store)) {
        // restricts the index to the positions of the list before it is used
        doFirstConsistencyCheck(store);
      }
      enforceSingletonIndex(store);
    } else {
      if (init.begin(store)) {
        doFirstConsistencyCheck(store);
      }
      updateValueBounds(store);
      if (valueHasChanged) {
        propagateValueChangedToIndex(store);
      }
      if (indexHasChanged) {
        propagateIndexChangedToValue(store);
        releaseUnselectableSupports(store);
      }
      if (!variableQueue.isEmpty()) {
        processVariableQueue(store);
      }
      if (indexHasChanged && index.singleton()) {
        enforceSingletonIndex(store);
      }
      indexHasChanged = false;
      valueHasChanged = false;
      variableQueue.clear();
    }
  }

  private void enforceSingletonIndex(Store store) {
    int position = index.value() - 1 - indexOffset;
    // under lazy clause generation a large value or list variable takes only the bounds of a
    // sparse other (AtomicTrail): every value removed between them would be an atom
    AtomicTrail.equate(store, value, list[position]);
  }

  private void doFirstConsistencyCheck(Store store) {
    index.domain.in(store.level, index, indexRange);
    IntDomain valDomain = new IntervalDomain();
    for (ValueEnumeration e = index.domain.valueEnumeration(); e.hasMoreElements(); ) {
      int position = e.nextElement() - 1 - indexOffset;
      valDomain.addDom(list[position].domain);
    }
    AtomicTrail.in(store, value, valDomain);
    valueHasChanged = true;
    indexHasChanged = true;
    variableQueue.addAll(Arrays.asList(list));
    buildSupports();
  }

  private void buildSupports() {
    supports = new IntDomain[list.length];
    IntDomain temp = value.domain.cloneLight();
    for (int i = list.length - 1; i >= 0; i--) {
      // a position the index cannot select supports no value, and it never becomes selectable again
      if (!temp.isEmpty() && index.domain.contains(i + 1 + indexOffset)) {
        IntDomain supported = temp.intersect(list[i].domain);
        // an empty intersection may be a shared empty domain, which the supports moved here later
        // would change for every domain
        supports[i] = supported.isEmpty() ? new IntervalDomain() : supported;
        if (!supports[i].isEmpty()) {
          temp = temp.subtract(supports[i]);
        }
      } else {
        supports[i] = new IntervalDomain();
      }
    }
  }

  private void updateValueBounds(Store store) {
    int valMin = IntDomain.MAX_INT;
    int valMax = IntDomain.MIN_INT;
    for (ValueEnumeration e = index.domain.valueEnumeration(); e.hasMoreElements(); ) {
      int position = e.nextElement() - 1 - indexOffset;
      int min = list[position].domain.min();
      int max = list[position].domain.max();
      valMin = Math.min(valMin, min);
      valMax = Math.max(valMax, max);
    }
    value.domain.in(store.level, value, valMin, valMax);
  }

  private void propagateValueChangedToIndex(Store store) {
    for (ValueEnumeration e = index.domain.valueEnumeration(); e.hasMoreElements(); ) {
      int position = e.nextElement() - 1 - indexOffset;
      if (!list[position].domain.isIntersecting(value.domain)) {
        index.domain.inComplement(store.level, index, position + 1 + indexOffset);
        detach(position);
      }
    }
  }

  private void propagateIndexChangedToValue(Store store) {
    IntDomain nextValueDomain = new IntervalDomain();
    int checkTrigger = value.getSize() - 1;
    boolean propagation = true;
    for (ValueEnumeration e = index.domain.valueEnumeration(); e.hasMoreElements(); ) {
      nextValueDomain.unionAdapt(list[e.nextElement() - 1 - indexOffset].dom());
      if (nextValueDomain.getSize() > checkTrigger) {
        if (nextValueDomain.contains(value.domain)) {
          propagation = false;
          break;
        } else {
          checkTrigger = nextValueDomain.getSize();
        }
      }
    }
    if (propagation) {
      AtomicTrail.in(store, value, nextValueDomain);
    }
  }

  private void processVariableQueue(Store store) {
    for (IntVar changedVar : variableQueue) {
      int position = mapping.get(changedVar);
      processLostSupports(store, changedVar, position);
      processIndexRemovalForDisjoint(store, changedVar, position);
    }
  }

  private void processLostSupports(Store store, IntVar changedVar, int position) {
    if (supports[position].isEmpty()) {
      return;
    }
    IntDomain lostSupports = supports[position].subtract(changedVar.domain);
    lostSupports.intersectAdapt(value.domain);
    if (lostSupports.isEmpty()) {
      return;
    }
    moveSupports(store, position, lostSupports);
  }

  /**
   * Moves the values of value supported at a position to other positions the index can select, and
   * removes from value those that have no other support. A set of more than {@link
   * #ENUMERATED_SUPPORTS} values moves by domain operations over its intervals: enumerating the
   * values of a wide interval, such as a list variable of 2^29 values, took hours, and under lazy
   * clause generation every value removed from value was an atom.
   */
  private void moveSupports(Store store, int position, IntDomain moving) {
    if (moving.getSize() <= ENUMERATED_SUPPORTS) {
      for (ValueEnumeration e = moving.valueEnumeration(); e.hasMoreElements(); ) {
        int support = e.nextElement();
        int nextSupportPosition = findNextSupportPosition(support);
        if (nextSupportPosition != -1) {
          supports[nextSupportPosition].unionAdapt(support);
          supports[position].subtractAdapt(support);
        } else {
          value.domain.inComplement(store.level, value, support);
        }
      }
      return;
    }
    IntDomain rest = moving;
    for (int i = 0; i < list.length && !rest.isEmpty(); i++) {
      if (i == position || !index.domain.contains(i + 1 + indexOffset)) {
        continue;
      }
      IntDomain moved = rest.intersect(list[i].domain);
      if (!moved.isEmpty()) {
        supports[i] = supports[i].union(moved);
        rest = rest.subtract(moved);
      }
    }
    // the values without another support stay with this position, as above
    supports[position] = supports[position].subtract(moving.subtract(rest));
    if (!rest.isEmpty()) {
      // under lazy clause generation a large value loses only the ends of rest (AtomicTrail)
      AtomicTrail.inComplement(store, value, rest);
    }
  }

  /**
   * Moves the values supported at positions the index can no longer select to other positions, and
   * removes from value those that have no other support.
   */
  private void releaseUnselectableSupports(Store store) {
    for (int position = 0; position < supports.length; position++) {
      if (supports[position].isEmpty() || index.domain.contains(position + 1 + indexOffset)) {
        continue;
      }
      IntDomain released = supports[position].intersect(value.domain);
      if (!released.isEmpty()) {
        moveSupports(store, position, released);
      }
    }
  }

  private int findNextSupportPosition(int lostSupport) {
    int endingPosition = generator.nextInt(list.length - 1);
    for (int i = endingPosition + 1; ; ) {
      if (i == list.length) {
        i = 0;
      }
      if (list[i].domain.contains(lostSupport) && index.domain.contains(i + 1 + indexOffset)) {
        return i;
      }
      if (i == endingPosition) {
        return -1;
      }
      i++;
    }
  }

  /**
   * Detaches the variable at a position that the index can no longer select. The index itself may
   * be on the list, and it must stay attached.
   */
  private void detach(int position) {
    if (list[position] != index) {
      list[position].removeConstraint(this);
    }
  }

  private void processIndexRemovalForDisjoint(Store store, IntVar changedVar, int position) {
    if (changedVar.domain.isIntersecting(value.domain)) {
      return;
    }
    index.domain.inComplement(store.level, index, position + 1 + indexOffset);
    detach(position);
    List<Integer> array = duplicates.get(changedVar);
    if (array != null) {
      for (int additionalPosition : array) {
        index.domain.inComplement(store.level, index, additionalPosition + 1 + indexOffset);
      }
    }
  }

  @Override
  public void impose(Store store) {

    super.impose(store);

    for (int i = 0; i < list.length; i++) {
      Integer oldInteger = mapping.put(list[i], i);
      if (oldInteger != null) {
        List<Integer> array = duplicates.get(list[i]);
        if (array != null) {
          array.add(i);
        } else {
          // mapping keeps the last position only, so the list of a repeated variable holds all
          // its positions, the first one included
          array = new ArrayList<>();
          array.add(oldInteger);
          array.add(i);
          duplicates.put(list[i], array);
        }
      }
    }
  }

  @Override
  public void queueVariable(int level, Var v) {

    if (v == index) {
      indexHasChanged = true;
      return;
    }

    if (v == value) {
      valueHasChanged = true;
      return;
    }

    variableQueue.add((IntVar) v);
  }

  @Override
  public boolean satisfied() {
    return satisfiedForVariableList(list, value);
  }

  @Override
  public String toString() {
    return buildToString("elementVariable", list, value, false);
  }

  @Override
  public Optional<List<Constraint>> simplify() {
    if (getClass() != ElementVariable.class) {
      return Optional.empty();
    }
    return ElementSimplification.variables(
        index,
        list,
        value,
        indexOffset,
        (i, l, offset) -> new ElementVariable(i, l, value, offset),
        (i, l, offset) -> new ElementInteger(i, l, value, offset));
  }

  @Override
  public ElementVariable copy(VarMap map) {
    return new ElementVariable(map.get(index), map.get(list), map.get(value), indexOffset);
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    return getClass() == ElementVariable.class
        && ElementVariableExplanation.explain(trail, entry, index, list, value, indexOffset, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return getClass() == ElementVariable.class
        && ElementVariableExplanation.explainFailure(trail, index, list, value, indexOffset, out);
  }

  /**
   * A failure weighs the index, the value and the list variables the index can still select, not
   * the whole list: on XCSP3 LangfordBin, where every cell of the sequence is in the list of every
   * element, weighing the whole list made dom/wdeg branch on the cells instead of the positions.
   */
  @Override
  public void increaseWeight() {
    if (!IS_INCREASE_WEIGHT_ENABLED) {
      return;
    }
    index.weight++;
    value.weight++;
    for (ValueEnumeration e = index.domain.valueEnumeration(); e.hasMoreElements(); ) {
      long p = (long) e.nextElement() - 1 - indexOffset;
      if (p >= 0 && p < list.length) {
        list[(int) p].weight++;
      }
    }
  }

  /**
   * Returns the variables of the list.
   *
   * @return a copy of the list, read at index - indexOffset from 1.
   */
  public IntVar[] variables() {
    return list.clone();
  }

  /**
   * Returns the variable equal to the selected list variable.
   *
   * @return the value variable.
   */
  public IntVar value() {
    return value;
  }
}
