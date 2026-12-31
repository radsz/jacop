/*
 * Knapsack.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2026 Radoslaw Szymanek and Wadeck Follonier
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

package org.jacop.constraints.knapsack;

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import lombok.Builder;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.RemoveLevelLate;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Linearizations;
import org.jacop.core.AffineView;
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

/**
 * It specifies a knapsack constraint. This implementation was inspired by the paper by Irit
 * Katriel, Meinolf Sellmann, Eli Upfal, Pascal Van Hentenryck: "Propagating Knapsack Constraints in
 * Sublinear Time", AAAI 2007: pp. 231-236.
 *
 * <p>Tha major extensions of that paper are the following. The quantity variables do not have to be
 * binary. The profit and capacity of the knapsacks do not have to be integers. In both cases, the
 * constraint accepts any finite domain variable.
 *
 * <p>This implementation is based on the implementation obtained by Wadeck Follonier during his
 * work on a student semester project.
 *
 * <p>We would like to thank Meinolf Sellmann for his appreciation of our work and useful comments.
 *
 * @author Radoslaw Szymanek and Wadeck Follonier
 * @version 5.0
 */
@Slf4j
public class Knapsack extends Constraint
    implements UsesQueueVariable,
        SatisfiedPresent,
        RemoveLevelLate,
        Copyable<Knapsack>,
        Explainable,
        PbEncodable,
        Linearizations.Relaxable {

  /** It specifies if any debugging information should be printed. */
  public static final boolean DEBUG_ALL = false;

  private static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * The number of consecutive calls of blockUpdate in which the minimal capacity and the minimal
   * profit raise each other before they jump to their least fixpoint. Other rules usually end such
   * a chain earlier, so the chain is left to them for a while.
   */
  private static final int CREEPING_ROUNDS = 64;

  // the passes of one consistency call after which the capacity and the profit are rounded to the
  // gcd of the weights and of the profits of the quantities not fixed; not under a proof, whose rup
  // steps cannot derive the rounding from the two rows
  private static final int GCD_PASSES = 8;

  // whether the LP relaxation gets the weight and profit rows, -Dorg.jacop.lp.knapsackRows=false
  private static final boolean LP_ROWS =
      !"false".equals(System.getProperty("org.jacop.lp.knapsackRows"));

  /**
   * The largest magnitude of the items accepted, see {@link #magnitude}. The tree, the dynamic
   * program and the pruning add weights and profits of the items in long arithmetic; below this
   * limit no such sum overflows, even with a weight bounded only by {@link Tree#NO_PRUNING} added.
   */
  public static final double MAGNITUDE_LIMIT = 0x1p61;

  /**
   * It specifies the current level of the constraint store at which the consistency function of
   * this constraint is being executed.
   */
  private int currentLevel;

  /**
   * The tree for the storing information about the maximalWeight, sum of weights and sum of
   * profits.
   */
  private Tree tree;

  /** The array of items present in the knapsack constraint. */
  private KnapsackItem[] items;

  /** This is a finite domain variable to specify the knapsack capacity. */
  protected IntVar knapsackCapacity;

  /** This is a finite domain variable to specify the knapsack profit. */
  protected IntVar knapsackProfit;

  /** It specifies mapping from variables into the leaf of the knapsack tree. */
  private Map<IntVar, TreeLeaf> variableLeafMapping;

  /** The current position of the critical item in the tree. */
  private TimeStampInt positionOfCriticalItem;

  /**
   * The store level at which the constraint was imposed. Removing that level removes the constraint
   * and empties the timestamps made by impose, so the levels removed from then on are ignored until
   * the constraint is imposed again.
   */
  private int imposedAt;

  /**
   * It stores all the leaves of the knapsack tree in one array. The leaves are sorted from the most
   * efficient to the least efficient.
   */
  private TreeLeaf[] leaves;

  /**
   * It stores for each level the leaves which have changed at this level. It is used by removeLevel
   * function. There is a limit at which leaves will not be added and the whole tree will be
   * updated.
   */
  private Map<Integer, List<TreeLeaf>> hashForUpdate;

  /**
   * It specifies the limit after which the changed leaves are not store and the remove level will
   * simply recompute attributes of all nodes in the knapsack tree. By default it is equal to
   * n/log(n), where n is the number of the items.
   */
  private int updateLimit;

  /**
   * It specifies if the constraint has already discovered to be unsatisfied during the imposition
   * stage.
   */
  private boolean impositionFailure;

  /**
   * It specifies the position of the last changed item which has been already been recomputed. It
   * helps to avoid recomputation of the same parts of the tree if consistency function of the
   * knapsack constraint is called multiple times within the same store level.
   */
  private int positionOfAlreadyUpdated;

  /**
   * The lowest level whose changes of the items are not yet applied to the tree. The store may
   * raise its level before the next consistency (Store.raiseLevelBeforeConsistency, set by
   * Alldistinct and others when imposed), so items changed at level l can reach the constraint
   * first at level l + 1, where the list of level l is not looked at.
   */
  private int pendingLevel = Integer.MAX_VALUE;

  /** It specifies if the knapsack tree requires an update. */
  private boolean needUpdate = true;

  /** It specifies if the consistency function should execute. */
  private boolean needConsistency = true;

  /** It specifies if the mandatory part of the consistency algorithm should be executed. */
  private boolean needMandatory = true;

  /** It specifies if the forbidden part of the consistency algortihm should be executed. */
  private boolean needForbidden = true;

  /** It specifies if the recomputation of the critical item should take place. */
  private boolean needCriticalUpdate = true;

  /** It specifies if the constraint is executing the consistency function. */
  private boolean inConsistency;

  /**
   * The number of the last consecutive calls of blockUpdate in which the minimal capacity was
   * raised by the minimal profit that the previous call raised by the minimal capacity, see {@link
   * #CREEPING_ROUNDS}. It and {@link #profitRaisedByWeight} only decide when to compute the least
   * fixpoint, so they are not restored on backtracking.
   */
  private int creepingRounds;

  /** It specifies if the last call of blockUpdate raised the minimal profit by the capacity. */
  private boolean profitRaisedByWeight;

  /**
   * Whether the constraint was written to a proof. A proof step must follow by unit propagation
   * from the rows of earlier reasons, which a jump to the least fixpoint need not, so a written
   * constraint does not jump.
   */
  private boolean encoded;

  /** It counts the number of time the consistency function has been executed. */
  private int countConsistency;

  /** Whether the dynamic program is used next to the relaxation. */
  private boolean useDynamicProgramming = true;

  // the ratio of the row of the last reason, for proofs
  private long[] lastRatio;

  /** The dynamic program propagating with this constraint, or null when it is not used. */
  private KnapsackDP dynamicProgram;

  /** It counts the number of times the queueVariable function has been executed. */
  private int countQueueVariable;

  /** It counts the number of time the removeLevel function has been executed. */
  private int countRemoveLevel;

  /**
   * It constructs an knapsack constraint.
   *
   * @param items list of items in knapsack with its weight, profit and quantity variable.
   * @param knapsackCapacity overall knapsack capacity.
   * @param knapsackProfit overall profit obtained by the items in the knapsack.
   */
  public Knapsack(KnapsackItem[] items, IntVar knapsackCapacity, IntVar knapsackProfit) {

    checkInputForNullness(
        new String[] {"items", "knapsackCapacity", "knapsackProfit"},
        items,
        new Object[] {knapsackCapacity},
        new Object[] {knapsackProfit});

    // it handles duplicates.
    commonInitialization(
        Arrays.stream(items).mapToInt(KnapsackItem::getProfit).toArray(),
        Arrays.stream(items).mapToInt(KnapsackItem::getWeight).toArray(),
        Arrays.stream(items).map(KnapsackItem::getQuantity).toArray(IntVar[]::new),
        knapsackCapacity,
        knapsackProfit);
    checkMagnitude();
  }

  /**
   * It constructs the knapsack constraint.
   *
   * @param profits the list of profits, each for the corresponding item no.
   * @param weights the list of weights, each for the corresponding item no.
   * @param quantity finite domain variable specifying allowed values for the vars.
   * @param knapsackCapacity finite domain variable specifying the capacity limit of the knapsack.
   * @param knapsackProfit finite domain variable defining the profit
   * @throws IllegalArgumentException if a quantity variable that is not fixed is the capacity or
   *     the profit, or has the same base as one of them or as another quantity variable (a view of
   *     it, or it a view of the other variable), or if the {@link #magnitude} of the items is
   *     beyond {@link #MAGNITUDE_LIMIT}.
   */
  @Builder
  public Knapsack(
      int[] profits,
      int[] weights,
      IntVar[] quantity,
      IntVar knapsackCapacity,
      IntVar knapsackProfit) {

    checkInputForNullness(
        new String[] {"profits", "weights", "quantity", "knapsackCapacity", "knapsackProfit"},
        new Object[] {profits},
        new Object[] {weights},
        quantity,
        new Object[] {knapsackCapacity},
        new Object[] {knapsackProfit});

    if (profits.length != weights.length) {
      throw new IllegalArgumentException(
          "Constraint Knapsack has profits and weights parameters of different length");
    }

    if (profits.length != quantity.length) {
      throw new IllegalArgumentException(
          "Constraint Knapsack has profits and quantity parameters of different length");
    }

    commonInitialization(profits, weights, quantity, knapsackCapacity, knapsackProfit);
    checkMagnitude();
  }

  /**
   * It returns the sum over the items of the larger of the weight and the profit times the width of
   * the domain of the quantity plus the largest absolute value in it. It bounds the sums of weights
   * and profits that the constraint forms: those of the remaining quantities and those of the
   * minimums already taken. An item listed several times counts several times, which only enlarges
   * the sum.
   *
   * @param weights the weights of the items.
   * @param profits the profits of the items.
   * @param quantity the quantities of the items.
   * @return the magnitude, in floating point.
   */
  public static double magnitude(int[] weights, int[] profits, IntVar[] quantity) {
    double sum = 0;
    for (int i = 0; i < quantity.length; i++) {
      double min = quantity[i].min();
      double max = quantity[i].max();
      double coefficient = Math.max(Math.abs((double) weights[i]), Math.abs((double) profits[i]));
      sum += coefficient * (max - min + Math.max(Math.abs(min), Math.abs(max)));
    }
    return sum;
  }

  // the long sums of the tree overflow beyond the magnitude limit, so the linear sums must be used
  private void checkMagnitude() {
    double magnitude =
        magnitude(
            Arrays.stream(items).mapToInt(KnapsackItem::getWeight).toArray(),
            Arrays.stream(items).mapToInt(KnapsackItem::getProfit).toArray(),
            Arrays.stream(items).map(KnapsackItem::getQuantity).toArray(IntVar[]::new));
    if (magnitude > MAGNITUDE_LIMIT) {
      throw new IllegalArgumentException(
          "Constraint Knapsack does not accept weights or profits times quantities beyond "
              + MAGNITUDE_LIMIT
              + " ("
              + magnitude
              + "); post the linear sums instead");
    }
  }

  private static IntVar base(IntVar v) {
    return v instanceof AffineView view ? view.base() : v;
  }

  private void commonInitialization(
      int[] profits,
      int[] weights,
      IntVar[] quantity,
      IntVar knapsackCapacity,
      IntVar knapsackProfit) {

    // a view stands for its base: a quantity that is a view of the capacity or the profit, or the
    // other way round, changes with it inside the constraint's own pruning
    IntVar capacityBase = base(knapsackCapacity);
    IntVar profitBase = base(knapsackProfit);
    for (IntVar q : quantity) {
      if (!q.singleton() && (base(q) == capacityBase || base(q) == profitBase)) {
        throw new IllegalArgumentException(
            "Constraint Knapsack does not accept quantity variable "
                + q.id()
                + " as the capacity or the profit; post the linear sums instead");
      }
    }
    // a repeated quantity becomes one item, but two quantities of one base cannot
    Map<IntVar, IntVar> quantityOfBase = new IdentityHashMap<>();
    for (IntVar q : quantity) {
      IntVar other = q.singleton() ? null : quantityOfBase.putIfAbsent(base(q), q);
      if (other != null && other != q) {
        throw new IllegalArgumentException(
            "Constraint Knapsack does not accept quantity variables "
                + other.id()
                + " and "
                + q.id()
                + " of one base variable; post the linear sums instead");
      }
    }

    numberId = idNumber.incrementAndGet();
    queueIndex = 1;

    /* We start to create an array of items */
    /* KKU- 2016/01/14, duplicated items are collected into a single item */
    LinkedHashMap<IntVar, KnapsackItem> itemPar = new LinkedHashMap<>();
    for (int i = 0; i < quantity.length; i++) {
      if (itemPar.get(quantity[i]) != null) {
        KnapsackItem ki = itemPar.get(quantity[i]);
        int nw;
        int np;
        try {
          nw = Math.addExact(ki.getWeight(), weights[i]);
          np = Math.addExact(ki.getProfit(), profits[i]);
        } catch (ArithmeticException _) {
          throw new IllegalArgumentException(
              "Knapsack: the weights or profits of "
                  + quantity[i]
                  + ", listed twice, exceed an int");
        }
        itemPar.put(quantity[i], new KnapsackItem(quantity[i], nw, np));
      } else {
        itemPar.put(quantity[i], new KnapsackItem(quantity[i], weights[i], profits[i]));
      }
    }

    items = itemPar.values().toArray(new KnapsackItem[0]);
    this.knapsackCapacity = knapsackCapacity;
    this.knapsackProfit = knapsackProfit;
    this.updateLimit = (int) (quantity.length / (Math.log(quantity.length) / Math.log(2)));

    setScope(Stream.concat(Arrays.stream(quantity), Stream.of(knapsackCapacity, knapsackProfit)));
  }

  /**
   * It decides whether the constraint also propagates with the dynamic program of {@link
   * KnapsackDP}, which is on by default. The dynamic program is domain consistent on the
   * quantities, but costs time proportional to the number of items times the remaining capacity, so
   * it runs only when its tables fit within {@link KnapsackDP#DEFAULT_LIMIT} and, during search,
   * only as often as its work budget allows (see {@link KnapsackDP}). It must be set before the
   * constraint is imposed.
   *
   * @param use true to also propagate with the dynamic program.
   * @return this constraint.
   */
  public Knapsack dynamicProgramming(boolean use) {
    this.useDynamicProgramming = use;
    return this;
  }

  @Override
  public void cleanAfterFailure() {
    inConsistency = false;
  }

  @Override
  public void removeLevelLate(int level) {

    if (positionOfCriticalItem == null) {
      // impose found the constraint inconsistent, so the tree is never updated
      return;
    }

    if (level <= imposedAt) {
      // the constraint went with the level of its imposition
      imposedAt = Integer.MAX_VALUE;
      return;
    }

    countRemoveLevel++;

    if (DEBUG_ALL) {

      /*
       It specifies how many removeLevel functions must be executed before the information about
       the constraint is being printed out.
      */
      int removeInfoFrom = 0;
      if (countRemoveLevel >= removeInfoFrom) {

        log.debug("Removelevel for {} is called.", level);
        log.debug("{}", displayQuantitiesInEfficiencyOrder());
      }
    }

    if (pendingLevel >= level) {
      // the changes of the removed levels are undone, and the tree is updated from them below
      pendingLevel = Integer.MAX_VALUE;
    }
    List<TreeLeaf> list = hashForUpdate.get(level);
    /* there was some change in this level */
    if (list != null) {
      /* use the array to update */
      if (list.size() > updateLimit) {
        tree.recompute();
      } else {
        tree.updateFromList(list, 0);
      }
      needCriticalUpdate = true;

      /* and then, we delete it */
      hashForUpdate.put(level, null);
      // The position belonged to the removed level. Applying the whole list of the level search
      // returns to is safe, since applying a leaf twice changes nothing.
      positionOfAlreadyUpdated = 0;
    }

    // The critical item and the optimal profit of the relaxation may come from a consistency at the
    // removed level (one that failed, for instance), so the next consistency computes them again.
    int criticalPosition = positionOfCriticalItem.value();
    if (criticalPosition < leaves.length) {
      tree.criticalLeaf = leaves[criticalPosition];
    }
    needCriticalUpdate = true;
  }

  /**
   * It makes sure that no item has a possibility to use more than available capacity.
   *
   * <p>quantity.max() * weight < remainingCapacity.
   *
   * @param store the constraint store responsible for stroing the problem.
   * @param parent the node from which the restriction of items quantities takes place (usually the
   *     root).
   * @param availableCapacity it specifies how much left there is a knapsack company.
   */
  private void restrictItemQuantity(Store store, TreeNode parent, long availableCapacity) {

    if (parent.getWMax() > availableCapacity) {

      // This is abrupt change outside normal mandatory/forbidden algorithm so it may influence
      // those algorithms. It is treated as outside change.
      inConsistency = false;

      TreeNode current;

      {
        /* left part */
        current = parent.left;
        if (!current.isLeaf()) {
          restrictItemQuantity(store, current, availableCapacity);
        } else if (current.getWMax() > availableCapacity) {

          IntVar quantity = ((TreeLeaf) current).quantity;

          if (ASSERTS_ENABLED && quantity.min() != ((TreeLeaf) current).slice) {
            throw new IllegalStateException(String.valueOf("Quantity.min is not equal slice."));
          }

          quantity.domain.inMax(
              store.level,
              quantity,
              toInt(
                  quantity.min()
                      + Math.floorDiv(availableCapacity, ((TreeLeaf) current).weightOfOne)));
        }
      }

      {
        /* right part */
        current = parent.right;
        if (!current.isLeaf()) {
          restrictItemQuantity(store, current, availableCapacity);
        } else if (current.getWMax() > availableCapacity) {

          TreeLeaf leaf = (TreeLeaf) current;

          long maxNoOfAllowed = Math.floorDiv(availableCapacity, leaf.getWeightOfOne());

          IntVar quantity = leaf.quantity;

          if (ASSERTS_ENABLED && quantity.min() != leaf.slice) {
            throw new IllegalStateException(String.valueOf("Quantity.min is not equal slice."));
          }

          quantity.domain.inMax(currentLevel, quantity, toInt(quantity.min() + maxNoOfAllowed));

          needUpdate = true;
        }
      }

      inConsistency = true;
    }
  }

  /**
   * It updates the knapsack tree to reflect all the changes which has happen since the last
   * execution of the consistency function. It will in particular update information about already
   * obtained profit as well as already used capacity. The domain of knapsack profit or capacity
   * variable may be reduced.
   */
  private void blockUpdate() {

    // It first updates the tree data structure.
    if (needUpdate) {
      needUpdate = false;

      if (pendingLevel < currentLevel) {
        // changes of a lower level that no consistency at that level applied
        tree.recompute();
        needCriticalUpdate = true;
      }
      pendingLevel = Integer.MAX_VALUE;
      List<TreeLeaf> list = hashForUpdate.get(currentLevel);
      if (list != null) {
        // there were too many updates to use incremental recomputation
        if (list.size() > updateLimit) {
          tree.recompute();
        } else {
          // there were few updates so each change is propagated up to the root.
          tree.updateFromList(list, positionOfAlreadyUpdated);
          positionOfAlreadyUpdated = list.size();
        }
        needCriticalUpdate = true;
      }
    }

    // It computes based on the minimum required profit a minimum required weight to get that
    // profit.
    applyMinWeightFromProfit();

    // It makes sure that knapsack capacity is within limits of already used capacity and the
    // maximal
    // remaining capacity which can be used.
    knapsackCapacity.domain.in(
        currentLevel,
        knapsackCapacity,
        toInt(tree.alreadyUsedCapacity),
        toInt(tree.alreadyUsedCapacity + tree.root.getWSum()));

    if (DEBUG_ALL) {
      log.debug("Capacity after potential update : {}", knapsackCapacity);
    }

    // It computes based on the minimum required capacity the minimum possible profit obtained if
    // that capacity is being used.
    applyMinProfitFromWeight();

    if (needCriticalUpdate) {
      // If there was an update which can shift critical item then critical item is recomputed.
      needCriticalUpdate = false;
      tree.updateCritical(knapsackCapacity.max() - tree.alreadyUsedCapacity);
      positionOfCriticalItem.update(tree.criticalLeaf.positionInTheTree);
    }

    // It computes the range for profit given the fact that we use the remaining weight optimally in
    // non-fractional fashion.
    knapsackProfit.domain.in(
        currentLevel,
        knapsackProfit,
        toInt(tree.alreadyObtainedProfit),
        toInt(tree.alreadyObtainedProfit + Tree.floorSafe(tree.optimalProfit)));

    if (DEBUG_ALL) {
      log.debug("Profit after potential update : {}", knapsackProfit);
    }
  }

  /**
   * It raises the minimal profit to the least profit of the minimal capacity. The rule and {@link
   * #applyMinWeightFromProfit} may raise each other by about one unit per call, hundreds of
   * millions of times, so a chain longer than {@link #CREEPING_ROUNDS} calls jumps to the least
   * fixpoint of the two rules at once.
   */
  private void applyMinProfitFromWeight() {
    profitRaisedByWeight = raiseMinProfitFromWeight();
    if (profitRaisedByWeight && !encoded && creepingRounds >= CREEPING_ROUNDS) {
      creepingRounds = 0;
      jumpToMinBoundsFixpoint();
    }
  }

  private boolean raiseMinProfitFromWeight() {
    if (knapsackCapacity.min() <= tree.alreadyUsedCapacity) {
      return false;
    }
    long minProfit = tree.computeMinProfit(knapsackCapacity.min() - tree.alreadyUsedCapacity);
    if (knapsackProfit.min() >= minProfit) {
      return false;
    }
    knapsackProfit.domain.inMin(currentLevel, knapsackProfit, toInt(minProfit));
    return true;
  }

  private void jumpToMinBoundsFixpoint() {
    long[] fixpoint =
        MinBoundsFixpoint.compute(
            leaves,
            knapsackCapacity.min() - tree.alreadyUsedCapacity,
            knapsackProfit.min() - tree.alreadyObtainedProfit,
            knapsackCapacity.max() - tree.alreadyUsedCapacity,
            knapsackProfit.max() - tree.alreadyObtainedProfit);
    if (fixpoint == null) {
      // the least fixpoint is above the maximal capacity or the maximal profit
      throw Store.failException;
    }
    knapsackCapacity.domain.inMin(
        currentLevel, knapsackCapacity, toInt(tree.alreadyUsedCapacity + fixpoint[0]));
    knapsackProfit.domain.inMin(
        currentLevel, knapsackProfit, toInt(tree.alreadyObtainedProfit + fixpoint[1]));
  }

  private void applyMinWeightFromProfit() {
    boolean raised = false;
    if (knapsackProfit.min() > tree.alreadyObtainedProfit) {
      long minWeight = tree.computeMinWeight(knapsackProfit.min() - tree.alreadyObtainedProfit);

      if (knapsackCapacity.min() < minWeight) {
        knapsackCapacity.domain.inMin(currentLevel, knapsackCapacity, toInt(minWeight));
        raised = true;
      }
    }
    creepingRounds = raised && profitRaisedByWeight ? creepingRounds + 1 : 0;
  }

  /**
   * It computes the profit which can be given up from the optimal profit of the relaxation before
   * reaching the minimal profit. It is slightly enlarged so that rounding errors of the floating
   * point computations can only weaken the pruning. The error is relative to the profits the
   * computations add and subtract, not to the slack: with quantities sliced at a far negative
   * minimum, the relaxation's profit is about 2^31 while the slack is a few units, and a margin
   * relative to the slack alone left a replaceable weight of 50 computed as 49.99999 and rounded
   * down to 49, a mandatory quantity one too large.
   */
  private double profitSlack() {
    double optimal = tree.optimalProfit + tree.alreadyObtainedProfit;
    double magnitude =
        (double) tree.root.getPSum()
            + Math.abs(tree.optimalProfit)
            + Math.abs((double) tree.alreadyObtainedProfit)
            + Math.abs((double) knapsackProfit.min());
    return optimal
        - knapsackProfit.min()
        + 1e-9 * Math.max(1.0, Math.abs(optimal))
        + 1e-10 * magnitude;
  }

  /** Clamps a value computed in long arithmetic into the int range used by the domains. */
  private static int toInt(long value) {
    return (int) Math.max(Integer.MIN_VALUE, Math.min(Integer.MAX_VALUE, value));
  }

  @Override
  public void consistency(Store store) {

    // A pass is not idempotent: pruning an item, the capacity or the profit can enable further
    // pruning, and the store does not re-queue this constraint for its own changes. Repeat a full
    // pass until a pass changes nothing.
    do {
      int passes = 0;
      do {
        store.propagationHasOccurred = false;
        singlePass(store);
        if (store.propagationHasOccurred) {
          setFlagsForCapacityOrProfit();
          if (++passes == GCD_PASSES && !encoded && !store.isProofLogging()) {
            roundToGcd();
          }
        }
      } while (store.propagationHasOccurred);
      // The dynamic program reports its own pruning; the changes reach this constraint through
      // queueVariable, so another pass of the relaxation runs only when it pruned.
    } while (dynamicProgram != null && dynamicProgram.propagateIfWorthIt(store));
  }

  /**
   * It rounds the capacity and the profit to the values the items reach: a quantity that is not
   * fixed changes the capacity by multiples of its weight and the profit by multiples of its
   * profit, so the capacity minus the weight of the minimal quantities is a multiple of the gcd of
   * the weights of those quantities, and the same for the profit. Without it a profit fixed to a
   * value that the gcd of the profits does not divide was found infeasible only once the bounds of
   * the quantities had crept by one per pass across their domains, hundreds of millions of passes.
   */
  private void roundToGcd() {
    long weightGcd = 0;
    long profitGcd = 0;
    long usedCapacity = 0;
    long obtainedProfit = 0;
    for (KnapsackItem item : items) {
      IntVar quantity = item.quantity;
      usedCapacity += (long) item.weight * quantity.min();
      obtainedProfit += (long) item.profit * quantity.min();
      if (!quantity.singleton()) {
        weightGcd = gcd(weightGcd, item.weight);
        profitGcd = gcd(profitGcd, item.profit);
      }
    }
    roundToResidue(knapsackCapacity, weightGcd, usedCapacity);
    roundToResidue(knapsackProfit, profitGcd, obtainedProfit);
  }

  // narrows the variable to the values congruent to the residue modulo g, for g > 1
  private void roundToResidue(IntVar v, long g, long residue) {
    if (g <= 1) {
      return;
    }
    long min = v.min() + Math.floorMod(residue - v.min(), g);
    long max = v.max() - Math.floorMod(v.max() - residue, g);
    if (min > max) {
      throw Store.failException;
    }
    v.domain.in(currentLevel, v, toInt(min), toInt(max));
  }

  private static long gcd(long p, long q) {
    while (q != 0) {
      long t = p % q;
      p = q;
      q = t;
    }
    return p;
  }

  private void singlePass(Store store) {

    // it is possible that there changes to variables which have no chance to cause any pruning.
    // it is already the case that constraint is not even notified of ANY pruning events.
    if (!needConsistency) {
      return;
    }

    if (impositionFailure) {
      throw Store.failException;
    }

    if (DEBUG_ALL) {
      log.debug("Entering consistency {}", this);
    }

    currentLevel = store.level;
    countConsistency++;
    inConsistency = true;
    needUpdate = true;

    blockUpdate();

    /*
     It specifies how many consistency functions must be executed before the information about the
     constraint is being printed out.
    */
    int consistencyInfoFrom = 0;
    if (DEBUG_ALL && countConsistency >= consistencyInfoFrom) {
      log.debug("{}", displayQuantitiesInEfficiencyOrder());
    }

    if (ASSERTS_ENABLED && !sliceInvariant()) {
      throw new IllegalStateException("Assertion failed");
    }

    if (DEBUG_ALL) {
      log.debug("Tree root \n{}", tree.root);
    }

    // it checks if not too many items exceeding the capacity constraints
    // have been put in knapsack.

    if (ASSERTS_ENABLED && !checkInvariants()) {
      throw new IllegalStateException("Assertion failed");
    }

    restrictItemQuantity(store, tree.root, knapsackCapacity.max() - tree.alreadyUsedCapacity);

    if (needUpdate) {
      blockUpdate();
      if (ASSERTS_ENABLED && !sliceInvariant()) {
        throw new IllegalStateException("Assertion failed");
      }
    }

    if (DEBUG_ALL) {
      log.debug("After single item restrictions {}", this);
    }

    if (DEBUG_ALL) {
      log.debug("Tree root \n{}", tree.root);
    }

    if (ASSERTS_ENABLED && !checkInvariants()) {
      throw new IllegalStateException("Assertion failed");
    }

    /* compute mandatory items using jump */
    if (needMandatory) {
      computeMandatory();
    }

    blockUpdate();

    if (ASSERTS_ENABLED && !checkInvariants()) {
      throw new IllegalStateException("Assertion failed");
    }
    if (ASSERTS_ENABLED && !sliceInvariant()) {
      throw new IllegalStateException("Assertion failed");
    }

    /* compute forbidden items using jump */
    if (needForbidden) {
      computeForbidden();
    }

    if (needMandatory || needForbidden) {
      blockUpdate();
      computeCritical();
    }

    blockUpdate();
    restrictByMaxProfitAndMinCapacity();

    blockUpdate();
    if (ASSERTS_ENABLED && !checkInvariants()) {
      throw new IllegalStateException("Assertion failed");
    }

    needConsistency = false;
    needUpdate = false;
    needCriticalUpdate = false;
    needMandatory = false;
    needForbidden = false;

    if (DEBUG_ALL && countConsistency >= consistencyInfoFrom) {
      log.debug("{}", displayQuantitiesInEfficiencyOrder());
    }

    inConsistency = false;
  }

  /**
   * It searches through a subset of right items to find the ones which can not be fully included
   * without violating the profit requirement in the knapsack constraint.
   */
  private void computeForbidden() {

    tree.initializeComputeForbidden();

    TreeLeaf leaf = tree.getLast();

    int criticalLeafPosition = tree.criticalLeaf.positionInTheTree;

    if (leaf.getWMax() == 0) {
      leaf = tree.findPreviousLeafAtLeastOfWeight(leaf, tree.currentWeight);
    }

    if (leaf == null) {
      return;
    }

    // Perform forbidden reasoning only on the right items.
    if (leaf.positionInTheTree <= criticalLeafPosition) {
      return;
    }

    // rounding errors may suggest that there is too little slack for an item.
    double profitSlack = profitSlack();

    while (true) {

      long intrusionWeight =
          tree.computeIntrusionWeight(
              leaf.weightOfOne, leaf.max(), leaf.profitOfOne, leaf.efficiency, profitSlack);

      long itemMaxWeight = (long) leaf.max() * leaf.weightOfOne;

      if (intrusionWeight < itemMaxWeight) {

        long forbiddenQuantity =
            Math.ceilDiv(itemMaxWeight - intrusionWeight, (long) leaf.weightOfOne);

        IntVar quantity = leaf.getQuantity();
        quantity.domain.inMax(currentLevel, quantity, toInt(quantity.max() - forbiddenQuantity));

        needUpdate = true;
      }

      if (DEBUG_ALL) {
        log.debug("Forbidden check for {} finished. Intrusion weight = {}", leaf, intrusionWeight);
      }

      leaf = tree.findPreviousLeafAtLeastOfWeight(leaf, tree.currentWeight);

      if (leaf == null) {
        break;
      }

      // Perform forbidden reasoning only on the right items.
      if (leaf.positionInTheTree <= criticalLeafPosition) {
        break;
      }
    }
  }

  /**
   * It prunes the quantities by the bounds reasoning of the two linear equalities in the directions
   * which the relaxation does not cover: no item can bring more profit than the maximal profit
   * allows, and an item must be taken if the other items can not reach the minimal capacity.
   */
  private void restrictByMaxProfitAndMinCapacity() {

    long profitAllowance = (long) knapsackProfit.max() - tree.alreadyObtainedProfit;
    long weightNeeded = (long) knapsackCapacity.min() - tree.alreadyUsedCapacity;
    boolean profitPrunes = profitAllowance < tree.root.getPSum();
    boolean weightPrunes = weightNeeded > tree.root.getWSum() - tree.root.getWMax();
    if (!profitPrunes && !weightPrunes) {
      return;
    }

    long weightSum = tree.root.getWSum();
    for (TreeLeaf leaf : leaves) {
      if (leaf.max() == 0) {
        continue;
      }
      IntVar quantity = leaf.getQuantity();
      int slice = leaf.slice;
      if (profitPrunes && leaf.getPSum() > profitAllowance) {
        quantity.domain.inMax(
            currentLevel,
            quantity,
            toInt(slice + Math.floorDiv(profitAllowance, (long) leaf.profitOfOne)));
        needUpdate = true;
      }
      long missingWeight = weightNeeded - (weightSum - leaf.getWSum());
      if (weightPrunes && missingWeight > 0) {
        quantity.domain.inMin(
            currentLevel,
            quantity,
            toInt(slice + (missingWeight + leaf.weightOfOne - 1) / leaf.weightOfOne));
        needUpdate = true;
      }
    }
  }

  /**
   * It computes the mandatory and the forbidden part of the knapsack pruning for the critical item,
   * the only item which can be both partially mandatory and partially forbidden.
   */
  private void computeCritical() {

    TreeLeaf critical = tree.criticalLeaf;
    if (critical.getWMax() == 0 || tree.root.getPSum() == 0) {
      return;
    }

    double profitSlack = profitSlack();
    long taken = tree.takenWeightOfCriticalItem;
    long replacable = tree.computeCriticalReplacableWeight(profitSlack);
    long intrusion = tree.computeCriticalIntrusionWeight(profitSlack);
    IntVar quantity = critical.getQuantity();
    int slice = critical.slice;

    if (replacable < taken) {
      long mandatoryQuantity =
          (taken - replacable + critical.weightOfOne - 1) / critical.weightOfOne;
      quantity.domain.inMin(currentLevel, quantity, toInt(slice + mandatoryQuantity));
      needUpdate = true;
    }

    if (taken + intrusion < critical.getWMax()) {
      long allowedQuantity = (taken + intrusion) / critical.weightOfOne;
      quantity.domain.inMax(currentLevel, quantity, toInt(slice + allowedQuantity));
      needUpdate = true;
    }
  }

  /** It computes the mandatory part of the knapsack pruning. */
  private void computeMandatory() {

    tree.initializeComputeMandatory();

    int criticalLeafPosition = tree.criticalLeaf.positionInTheTree;

    TreeLeaf leaf = tree.getFirst();

    if (leaf.getWMax() == 0) {
      leaf = tree.findNextLeafAtLeastOfWeight(leaf, tree.currentWeight);
    }

    if (leaf == null) {
      return;
    }

    // Perform mandatory reasoning only on the left items.
    if (leaf.positionInTheTree >= criticalLeafPosition) {
      return;
    }

    double profitSlack = profitSlack();

    while (true) {

      long replacableWeight =
          tree.computeReplacableWeight(
              leaf.weightOfOne, leaf.max(), leaf.profitOfOne, leaf.efficiency, profitSlack);

      long itemMaxWeight = (long) leaf.max() * leaf.weightOfOne;

      if (replacableWeight < itemMaxWeight) {

        long mandatoryWeight = itemMaxWeight - replacableWeight;
        long mandatoryQuantity = Math.ceilDiv(mandatoryWeight, (long) leaf.weightOfOne);

        IntVar quantity = leaf.getQuantity();
        quantity.domain.inMin(currentLevel, quantity, toInt(quantity.min() + mandatoryQuantity));

        needUpdate = true;
      }

      if (DEBUG_ALL) {
        log.debug("Mandatory check for {} finished. MaxWeight = {}", leaf, replacableWeight);
      }

      leaf = tree.findNextLeafAtLeastOfWeight(leaf, tree.currentWeight);

      if (leaf == null) {
        break;
      }

      // Perform mandatory reasoning only on the left items.
      if (leaf.positionInTheTree >= criticalLeafPosition) {
        break;
      }
    }
  }

  @Override
  public void impose(Store store) {

    // the domains may be wider than at the construction when the constraint is imposed again
    checkMagnitude();
    store.registerRemoveLevelLateListener(this);
    imposedAt = store.level;

    // an object imposed again (LcgSolver.lend, release) starts afresh
    impositionFailure = false;
    positionOfCriticalItem = null;
    pendingLevel = Integer.MAX_VALUE;
    positionOfAlreadyUpdated = 0;
    inConsistency = false;
    setFlagsForCapacityOrProfit();

    hashForUpdate = new HashMap<>();

    if (useDynamicProgramming) {
      dynamicProgram =
          new KnapsackDP(
              Arrays.stream(items).mapToInt(KnapsackItem::getProfit).toArray(),
              Arrays.stream(items).mapToInt(KnapsackItem::getWeight).toArray(),
              Arrays.stream(items).map(KnapsackItem::getQuantity).toArray(IntVar[]::new),
              knapsackCapacity,
              knapsackProfit);
    }

    /* We sort it with a sorting method */
    Arrays.sort(items);

    /*
     * We create the tree from the items and initialize the positionsInTree
     */

    IntVar zero = new IntVar(store, 0, 0);

    leaves = new TreeLeaf[items.length];

    variableLeafMapping = Var.createEmptyPositioning();

    tree = new Tree(items, variableLeafMapping, leaves, zero);

    if (knapsackCapacity.max() >= tree.alreadyUsedCapacity) {
      tree.updateCritical(knapsackCapacity.max() - tree.alreadyUsedCapacity);
      positionOfCriticalItem = new TimeStampInt(store, tree.criticalLeaf.positionInTheTree);
    } else {
      impositionFailure = true;
    }

    if (tree.root.getPSum() + tree.alreadyObtainedProfit < knapsackProfit.min()) {
      impositionFailure = true;
    }

    if (tree.root.getWSum() + tree.alreadyUsedCapacity < knapsackCapacity.min()) {
      impositionFailure = true;
    }

    if (DEBUG_ALL) {

      if (!impositionFailure) {
        log.debug("The impose function is completed. ");
      } else {
        log.debug("The impose function has already detected inconsistency.");
      }

      log.debug("{}", this);
      log.debug("{}", tree.toString());
    }

    super.impose(store);
  }

  private void queueVariableLogDebug() {
    if (DEBUG_ALL) {
      int queueInfoFrom = 0;
      if (countQueueVariable >= queueInfoFrom) {
        log.debug("queueVariable is executed for the {}-th time", countQueueVariable);
        log.debug("{}", displayQuantitiesInEfficiencyOrder());
      }
    }
  }

  private void setFlagsForCapacityOrProfit() {
    needConsistency = true;
    needForbidden = true;
    needMandatory = true;
    needUpdate = true;
    needCriticalUpdate = true;
  }

  private void addToUpdateListIfNeeded(int level, TreeLeaf leafForV) {
    pendingLevel = Math.min(pendingLevel, level);
    List<TreeLeaf> list = hashForUpdate.get(level);
    if (list == null) {
      list = new ArrayList<>();
      hashForUpdate.put(level, list);
      positionOfAlreadyUpdated = 0;
    }
    if (list.size() <= updateLimit) {
      list.add(leafForV);
    }
  }

  private void applyMaxBoundChangeFlags(TreeLeaf leafForV, boolean leftToCrit) {
    if (leftToCrit) {
      needConsistency = true;
      needMandatory = true;
      needForbidden = true;
      needCriticalUpdate = true;
    } else {
      needConsistency = true;
      if (leafForV.positionInTheTree <= tree.criticalRightLeaf) {
        needMandatory = true;
      }
    }
  }

  private void applyMinBoundChangeFlags(TreeLeaf leafForV, boolean leftToCrit) {
    if (leftToCrit) {
      needConsistency = true;
      if (leafForV.positionInTheTree >= tree.criticalLeftLeaf) {
        needForbidden = true;
      }
    } else {
      needConsistency = true;
      needMandatory = true;
      needForbidden = true;
      needCriticalUpdate = true;
    }
  }

  @Override
  public void queueVariable(int level, Var v) {

    if (impositionFailure) {
      return;
    }

    countQueueVariable++;
    queueVariableLogDebug();

    if (v == knapsackCapacity || v == knapsackProfit) {
      if (inConsistency) {
        return;
      }
      setFlagsForCapacityOrProfit();
      return;
    }

    final TreeLeaf leafForV = variableLeafMapping.get(v);
    final boolean maxBoundHasChanged = leafForV.hasMaxChanged();
    final boolean minBoundHasChanged = leafForV.hasMinChanged();

    if (maxBoundHasChanged || minBoundHasChanged) {
      addToUpdateListIfNeeded(level, leafForV);
      needUpdate = true;
    }

    if (inConsistency) {
      return;
    }

    final boolean leftToCrit = leafForV.positionInTheTree < positionOfCriticalItem.value();

    if (maxBoundHasChanged) {
      applyMaxBoundChangeFlags(leafForV, leftToCrit);
    }
    if (minBoundHasChanged) {
      applyMinBoundChangeFlags(leafForV, leftToCrit);
    }
  }

  @Override
  public int numberArgs() {
    return items.length + 2;
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    // The dynamic program also prunes values inside the domains, so it is called on any change.
    return useDynamicProgramming ? IntDomain.ANY : IntDomain.BOUND;
  }

  @Override
  public boolean satisfied() {

    if (!knapsackProfit.singleton()) {
      return false;
    }

    if (!knapsackCapacity.singleton()) {
      return false;
    }

    if (tree.root.getWSum() != 0) {
      return false;
    }

    if (tree.alreadyObtainedProfit != knapsackProfit.value()) {
      return false;
    }

    return tree.alreadyUsedCapacity == knapsackCapacity.value();
  }

  // the surrogate rows of the items, whose explanations are checked to imply the atom
  private KnapsackExplanation explanation() {
    int n = items.length;
    IntVar[] quantity = new IntVar[n];
    int[] weight = new int[n];
    int[] profit = new int[n];
    for (int i = 0; i < n; i++) {
      quantity[i] = items[i].quantity;
      weight[i] = items[i].weight;
      profit[i] = items[i].profit;
    }
    return new KnapsackExplanation(quantity, weight, profit, knapsackCapacity, knapsackProfit);
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    lastRatio = null;
    if (getClass() != Knapsack.class) {
      return false;
    }
    KnapsackExplanation e = explanation();
    boolean explained = e.explain(trail, entry, out);
    lastRatio = e.ratio;
    return explained;
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    lastRatio = null;
    if (getClass() != Knapsack.class) {
      return false;
    }
    KnapsackExplanation e = explanation();
    boolean explained = e.explainFailure(trail, out);
    lastRatio = e.ratio;
    return explained;
  }

  /**
   * Returns the ratio {a, b} of the row b * (sum(p[i] * q[i]) - profit) - a * (sum(w[i] * q[i]) -
   * capacity) = 0 whose bounds gave the last reason of {@link #explain} or {@link #explainFailure},
   * for proofs; null when the reason was not one of a row.
   *
   * @return the ratio, or null
   */
  public long[] explanationRatio() {
    return lastRatio;
  }

  /**
   * Returns the two equalities of the constraint, sum(w[i] * q[i]) - capacity = 0 and sum(p[i] *
   * q[i]) - profit = 0.
   *
   * @return the weight row and the profit row
   */
  public LinearForm[] rows() {
    int n = items.length;
    IntVar[] vars = new IntVar[n + 1];
    long[] w = new long[n + 1];
    long[] p = new long[n + 1];
    for (int i = 0; i < n; i++) {
      vars[i] = items[i].quantity;
      w[i] = items[i].weight;
      p[i] = items[i].profit;
    }
    vars[n] = knapsackCapacity;
    w[n] = -1;
    IntVar[] profitVars = Arrays.copyOf(vars, n + 1);
    profitVars[n] = knapsackProfit;
    p[n] = -1;
    return new LinearForm[] {
      new LinearForm(vars, w, 0, LinearForm.EQ), new LinearForm(profitVars, p, 0, LinearForm.EQ)
    };
  }

  /**
   * Returns the weight and profit rows ({@link #rows()}) for the LP relaxation, unless {@code
   * -Dorg.jacop.lp.knapsackRows=false}.
   *
   * @return the rows
   */
  @Override
  public List<LinearForm> relaxation() {
    return LP_ROWS ? Arrays.asList(rows()) : List.of();
  }

  /**
   * Writes the two equalities; the proof derives the row of each reason from them. The dynamic
   * program prunes values that no row implies, so a constraint that uses it is not written.
   */
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != Knapsack.class || useDynamicProgramming) {
      return false;
    }
    for (LinearForm row : rows()) {
      model.linear(row);
    }
    encoded = true;
    return true;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder();

    result.append(id()).append(" : Knapsack( [");
    for (int i = 0; i < items.length; i++) {
      result.append(items[i].toString());
      if (i < items.length - 1) {
        result.append(", ");
      }
    }
    result.append("], Capacity: ").append(knapsackCapacity);
    result.append(", Profit: ").append(knapsackProfit);
    result.append("])");

    return result.toString();
  }

  /**
   * It checks that the minimal values of items are contributing correctly towards tree already
   * obtained profit, as well as already used capacity.
   *
   * @return true to specify that invariants are maintained correctly.
   */
  private boolean sliceInvariant() {

    long alreadyObtainedProfit = 0;
    long alreadyUsedCapacity = 0;

    // a quantity with a negative minimum has a negative slice, which the tree counts too
    for (TreeLeaf leave : leaves) {
      alreadyObtainedProfit += (long) leave.slice * leave.getProfitOfOne();
      alreadyUsedCapacity += (long) leave.slice * leave.getWeightOfOne();
    }

    if (ASSERTS_ENABLED && alreadyObtainedProfit != tree.alreadyObtainedProfit) {
      throw new IllegalStateException(
          String.valueOf("Already obtained profit is not correctly maintained."));
    }

    if (ASSERTS_ENABLED && alreadyUsedCapacity != tree.alreadyUsedCapacity) {
      throw new IllegalStateException(
          String.valueOf("Already used capacity is not correctly maintained."));
    }

    return true;
  }

  private String displayQuantitiesInEfficiencyOrder() {

    StringBuilder result = new StringBuilder();

    result.append("[ ");

    for (KnapsackItem item : items) {
      result.append(item.getQuantity().domain).append(" ");
    }

    result.append("]");

    return result.toString();
  }

  /**
   * It verifies that leaves within tree have properly reflected slice variables within the items.
   */
  private boolean checkInvariants() {

    for (TreeLeaf leaf : leaves) {
      if (ASSERTS_ENABLED && leaf.slice != leaf.quantity.min()) {
        throw new IllegalStateException(
            String.valueOf("Slice variable has not been adjusted to leaf quantity" + leaf));
      }
    }

    long overallProfit = 0;
    long overallCapacity = 0;
    long maxLeafCapacity = 0;

    for (TreeLeaf leaf : leaves) {
      overallProfit += leaf.getPSum();
      overallCapacity += leaf.getWSum();
      maxLeafCapacity = Math.max(maxLeafCapacity, leaf.getWMax());
    }

    if (ASSERTS_ENABLED && overallProfit != tree.root.getPSum()) {
      throw new IllegalStateException(
          String.valueOf(
              "Sum of profits for the tree does not reflect the quantity variables state"));
    }
    if (ASSERTS_ENABLED && overallCapacity != tree.root.getWSum()) {
      throw new IllegalStateException(
          String.valueOf(
              "Sum of capacities for the tree does not reflect the quantity variables state"));
    }
    if (ASSERTS_ENABLED && maxLeafCapacity != tree.root.getWMax()) {
      throw new IllegalStateException(
          String.valueOf(
              "Max of capacities for the tree does not reflect the quantity variables state"));
    }

    return true;
  }

  @Override
  public Knapsack copy(VarMap map) {
    int[] profits = new int[items.length];
    int[] weights = new int[items.length];
    IntVar[] quantity = new IntVar[items.length];
    for (int i = 0; i < items.length; i++) {
      profits[i] = items[i].getProfit();
      weights[i] = items[i].getWeight();
      quantity[i] = map.get(items[i].getQuantity());
    }
    return new Knapsack(
            profits, weights, quantity, map.get(knapsackCapacity), map.get(knapsackProfit))
        .dynamicProgramming(useDynamicProgramming);
  }
}
