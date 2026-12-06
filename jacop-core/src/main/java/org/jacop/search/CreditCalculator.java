/*
 * CreditCalculator.java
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

package org.jacop.search;

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.Arrays;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * Defines functionality of credit search. Plugin in this object into search to change your depth
 * first search into credit search. It has to be plugin as ExitChildListener, TimeOutListener, and
 * Consistency Listener, and also as ExitListener when the search labels more than once (a
 * sub-search of a sequence, a search under restarts): each labeling is then a credit search of its
 * own.
 *
 * <p>The root gets all the credits (at least one). A node with two or more credits gives the left
 * child half of them, rounded up, and the right child the rest; the credits a child does not use
 * (all of them when it fails at once, all but one when it is a leaf) go back to its parent, to the
 * right child after a left child and further up after a right child. A node with one credit, or a
 * node at the maximal depth with at least one credit, uses one credit and searches its subtree with
 * at most the given number of backtracks: a right branch in that subtree uses one backtrack and is
 * not explored when none is left. A node at the maximal depth sends its other credits back to its
 * parent.
 *
 * @param <T> type of variable being used in the search.
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
public class CreditCalculator<T extends Var>
    implements ExitChildListener<T>, TimeOutListener, ConsistencyListener, ExitListener {

  private static final byte PENDING = 0;

  private static final byte LEFT = 1;

  private static final byte RIGHT = 2;

  boolean timeOut;

  int backtracks;

  int currentBacktracks;

  final int credit;

  final int maxDepth;

  /** The number of open nodes, the nodes on the path to the current node, the current one last. */
  int size;

  /** The credits each open node received. */
  int[] credits = new int[16];

  /** The credits an open node keeps for its left child. */
  int[] creditsLeft = new int[16];

  /** The credits an open node keeps for its right child. */
  int[] creditsRight = new int[16];

  /** The credits an open node returns to its parent once it is explored. */
  int[] spare = new int[16];

  /** The branch an open node explores: none yet, the left one or the right one. */
  byte[] branch = new byte[16];

  ConsistencyListener[] consistencyListeners;
  ExitChildListener<T>[] exitChildListeners;
  TimeOutListener[] timeOutListeners;
  ExitListener[] exitListeners;

  /**
   * The constructor allows to specify number of credits. Credits of the parent are divided equally
   * among children. As soon a node has only one credit, there is a restriction how many backtracks
   * can be performed in search in the left and right child altogether. If nodes are at maxDepth
   * then the credits are not splitted among children but sent back to the parent for use in other
   * parts of the tree. In a nutshell, there are maximally credit number of search subtrees attached
   * at depth no lower than max depth with a maximumally number of backtracks performed in those
   * subtrees. This approach allows to limit detrimental effect of early mistake which can not be
   * proven easily by a backtrack search.
   *
   * @param credit the number of credits given to a search.
   * @param backtracks the maximum number of allowed backtracks from the node which has no remaining
   *     credits.
   * @param maxDepth the maximum depth at which it is still alowed to distribute credits.
   */
  public CreditCalculator(int credit, int backtracks, int maxDepth) {

    if (ASSERTS_ENABLED && maxDepth < 1) {
      throw new IllegalStateException("Assertion failed");
    }

    this.credit = Math.max(credit, 1);
    this.backtracks = backtracks;
    this.maxDepth = maxDepth;
    currentBacktracks = backtracks;
  }

  /**
   * The constructor allows to specify number of credits. Credits of the parent are divided equally
   * among children. As soon a node has only one credit, there is a restriction how many backtracks
   * can be performed in search in the left and right child altogether. This approach allows to
   * limit detrimental effect of early mistake which can not be proven easily by a backtrack search.
   *
   * @param credit the number of credits given to a search.
   * @param backtracks the maximum number of allowed backtracks from the node which has no remaining
   *     credits.
   */
  public CreditCalculator(int credit, int backtracks) {
    this(credit, backtracks, Integer.MAX_VALUE);
  }

  @Override
  public String toString() {

    StringBuilder desc = new StringBuilder();

    desc.append("credit-right\n");
    for (int k = 0; k < size; k++) {
      desc.append(creditsRight[k]).append(" ");
    }

    desc.append("\n");

    desc.append("credit-left\n");
    for (int k = 0; k < size; k++) {
      desc.append(creditsLeft[k]).append(" ");
    }

    desc.append("\n");

    desc.append("currentLevel ").append(size - 1).append("\n");
    desc.append("currentBacktracks ").append(currentBacktracks).append("\n");
    desc.append("leftChild? ").append(size == 0 || branch[size - 1] != RIGHT);
    return desc.toString();
  }

  /**
   * It is executed right after consistency of the current search node. The return code specifies if
   * the search should continue with or exit the current search node.
   */
  public boolean executeAfterConsistency(boolean consistent) {

    // the credits of this node come from its parent, the last open node, or it is the root
    int received;
    int parent = size - 1;
    if (parent < 0) {
      // the root of a new labeling: a time-out of an earlier one (a node limit that a caller lifts
      // to label again) no longer refuses right branches
      timeOut = false;
      received = credit;
    } else if (branch[parent] == RIGHT) {
      received = creditsRight[parent];
      creditsRight[parent] = 0;
    } else {
      branch[parent] = LEFT;
      received = creditsLeft[parent];
      creditsLeft[parent] = 0;
    }

    if (consistent) {
      open(received);
    } else {
      giveBack(received);
    }

    if (consistencyListeners != null) {
      return delegateConsistencyListeners(consistent);
    }

    return consistent;
  }

  private void open(int received) {
    if (size == credits.length) {
      int length = 2 * size;
      credits = Arrays.copyOf(credits, length);
      creditsLeft = Arrays.copyOf(creditsLeft, length);
      creditsRight = Arrays.copyOf(creditsRight, length);
      spare = Arrays.copyOf(spare, length);
      branch = Arrays.copyOf(branch, length);
    }
    credits[size] = received;
    branch[size] = PENDING;
    if (received > 1 && size < maxDepth) {
      creditsRight[size] = received / 2;
      creditsLeft[size] = received - creditsRight[size];
      spare[size] = 0;
    } else {
      creditsLeft[size] = 0;
      creditsRight[size] = 0;
      spare[size] = 0;
      if (received >= 1) {
        // one credit is used by a search of this subtree with a limited number of backtracks
        currentBacktracks = backtracks;
        spare[size] = received - 1;
      }
    }
    size++;
  }

  /** Gives the credits a node did not use back to its parent. */
  private void giveBack(int unused) {
    int parent = size - 1;
    if (parent < 0 || unused == 0) {
      return;
    }
    if (branch[parent] == LEFT) {
      creditsRight[parent] += unused;
    } else if (branch[parent] == RIGHT) {
      spare[parent] += unused;
    }
  }

  /** Closes the last open node and gives its unused credits back to its parent. */
  private void close() {
    if (size == 0) {
      return;
    }
    size--;
    int unused;
    if (branch[size] == PENDING) {
      // a leaf uses one credit
      unused = Math.max(credits[size] - 1, 0);
    } else {
      unused = spare[size] + creditsLeft[size] + creditsRight[size];
    }
    giveBack(unused);
  }

  /** Closes a leaf that is the child of the node whose child is exited now. */
  private void closeLeaf() {
    if (size > 0 && branch[size - 1] == PENDING) {
      close();
    }
  }

  private boolean delegateConsistencyListeners(boolean consistent) {
    boolean code = false;
    for (ConsistencyListener consistencyListener : consistencyListeners) {
      code |= consistencyListener.executeAfterConsistency(consistent);
    }
    return code;
  }

  /**
   * Ends a labeling: the next one starts from the root with all the credits, even when the root of
   * this one was a leaf, which no exit of a child closes.
   */
  @Override
  public void executedAtExit(Store store, int solutionsNo) {
    size = 0;
    if (exitListeners != null) {
      for (ExitListener exitListener : exitListeners) {
        exitListener.executedAtExit(store, solutionsNo);
      }
    }
  }

  /** It is executed right after time out is determined. */
  public void executedAtTimeOut(int noSolutions) {

    if (noSolutions == 0) {
      timeOut = true;
    }

    if (timeOutListeners != null) {
      for (TimeOutListener timeOutListener : timeOutListeners) {
        timeOutListener.executedAtTimeOut(noSolutions);
      }
    }
  }

  /**
   * It is executed after exiting the left child. The parameters specify the variable and value used
   * in the choice point. The parameter status specifies the return code from the child. The return
   * parameter of this function specifies if the search should continue undisturbed or exit the
   * current search node with false.
   */
  public boolean leftChild(T v, int value, boolean status) {

    if (status) {
      closeLeaf();
      close();
      if (exitChildListeners != null) {
        boolean code = false;
        for (ExitChildListener<T> exitChildListener : exitChildListeners) {
          code |= exitChildListener.leftChild(v, value, true);
        }
        return code;
      }
      return true;
    }

    if (!rightAllowed()) {
      close();
      if (exitChildListeners != null) {
        for (ExitChildListener<T> exitChildListener : exitChildListeners) {
          exitChildListener.leftChild(v, value, false);
        }
      }
      return false;
    }

    if (exitChildListeners != null) {
      boolean code = false;
      for (ExitChildListener<T> exitChildListener : exitChildListeners) {
        code |= exitChildListener.leftChild(v, value, false);
      }
      if (!code) {
        close();
      }
      return code;
    }
    return true;
  }

  /**
   * It is executed after exiting the left child. The parameters specify the choice point. The
   * parameter status specifies the return code from the child. The return parameter of this
   * function specifies if the search should continue undisturbed or exit the current search node.
   * If the left child has exhausted backtracks allowance then this function will return false so
   * the right child will not be explored.
   */
  public boolean leftChild(PrimitiveConstraint choice, boolean status) {

    if (status) {
      closeLeaf();
      close();
      if (exitChildListeners != null) {
        boolean code = false;
        for (ExitChildListener<T> exitChildListener : exitChildListeners) {
          code |= exitChildListener.leftChild(choice, true);
        }
        return code;
      }
      return true;
    }

    if (!rightAllowed()) {
      close();
      if (exitChildListeners != null) {
        for (ExitChildListener<T> exitChildListener : exitChildListeners) {
          exitChildListener.leftChild(choice, false);
        }
      }
      return false;
    }

    if (exitChildListeners != null) {
      boolean code = false;
      for (ExitChildListener<T> exitChildListener : exitChildListeners) {
        code |= exitChildListener.leftChild(choice, false);
      }
      if (!code) {
        close();
      }
      return code;
    }
    return true;
  }

  /**
   * Decides, after the left child of the last open node failed, if its right child is explored: it
   * is when the node keeps credits for it or, in a subtree searched with limited backtracks, when a
   * backtrack is left, which it then uses.
   */
  private boolean rightAllowed() {
    closeLeaf();
    if (size == 0 || timeOut) {
      return false;
    }
    int node = size - 1;
    if (creditsRight[node] > 0) {
      branch[node] = RIGHT;
      return true;
    }
    if (currentBacktracks > 0) {
      currentBacktracks--;
      branch[node] = RIGHT;
      return true;
    }
    return false;
  }

  /** Exiting the right child closes the node it belongs to. */
  public void rightChild(T v, int value, boolean status) {

    closeLeaf();
    close();

    if (exitChildListeners != null) {
      for (ExitChildListener<T> exitChildListener : exitChildListeners) {
        exitChildListener.rightChild(v, value, status);
      }
    }
  }

  /**
   * Handles exiting the right child when choice points are constraint-based: it closes the node it
   * belongs to.
   *
   * @param choice the constraint used as the choice point.
   * @param status the return code from the right child.
   */
  public void rightChild(PrimitiveConstraint choice, boolean status) {

    closeLeaf();
    close();

    if (exitChildListeners != null) {
      for (ExitChildListener<T> exitChildListener : exitChildListeners) {
        exitChildListener.rightChild(choice, status);
      }
    }
  }

  public void setChildrenListeners(ConsistencyListener[] children) {
    consistencyListeners = children;
  }

  public void setChildrenListeners(ExitChildListener<T>[] children) {

    exitChildListeners = children;
  }

  public void setChildrenListeners(TimeOutListener[] children) {

    timeOutListeners = children;
  }

  /**
   * Sets a single consistency listener as child.
   *
   * @param child the consistency listener to set.
   */
  public void setChildrenListeners(ConsistencyListener child) {
    consistencyListeners = new ConsistencyListener[1];
    consistencyListeners[0] = child;
  }

  /**
   * Sets a single exit child listener as child.
   *
   * @param child the exit child listener to set.
   */
  @SuppressWarnings("unchecked")
  public void setChildrenListeners(ExitChildListener<T> child) {
    exitChildListeners = new ExitChildListener[1];
    exitChildListeners[0] = child;
  }

  /**
   * Sets a single time-out listener as child.
   *
   * @param child the time-out listener to set.
   */
  public void setChildrenListeners(TimeOutListener child) {

    timeOutListeners = new TimeOutListener[1];
    timeOutListeners[0] = child;
  }

  @Override
  public void setChildrenListeners(ExitListener[] children) {
    exitListeners = children;
  }

  /**
   * Sets a single exit listener as child.
   *
   * @param child the exit listener to set.
   */
  @Override
  public void setChildrenListeners(ExitListener child) {
    exitListeners = new ExitListener[] {child};
  }
}
