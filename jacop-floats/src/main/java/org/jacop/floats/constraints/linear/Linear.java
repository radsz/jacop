/*
 * Linear.java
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.floats.constraints.linear;

import java.io.Serializable;
import java.math.BigDecimal;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.DoubleStream;
import java.util.stream.Stream;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.IntDomain;
import org.jacop.core.Store;
import org.jacop.core.TimeStamp;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatInterval;
import org.jacop.floats.core.FloatVar;

/**
 * Linear constraint implements the weighted summation over several Variable's . It provides the
 * weighted sum from all Variable's on the list. The weights must be positive integers.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
@SuppressWarnings("serial")
public class Linear extends PrimitiveConstraint implements UsesQueueVariable {

  /** Defines relations. */
  public static final byte EQ = 0;

  public static final byte LT = 1;
  public static final byte LE = 2;
  public static final byte NE = 3;
  public static final byte GT = 4;
  public static final byte GE = 5;

  /** Defines negated relations. */
  static final byte[] NEG_REL = {
    NE, // EQ=0,
    GE, // LT=1,
    GT, // LE=2,
    EQ, // NE=3,
    LE, // GT=4,
    LT // GE=5;
  };

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * Leaf node of each variable, by its position in {@link #list}. With {@link #queue} this replaces
   * a LinkedHashSet of changed variables and a map from variables to nodes: queueVariable runs for
   * every change of every variable of the constraint, and the hashing was a tenth of the solving
   * time of linear-heavy float models. The order is the same (first queued, first propagated; a
   * variable already queued keeps its place), so the pruning is identical.
   */
  private VariableNode[] nodes;

  /**
   * For lists too long for a linear scan: an open-addressing table from a variable's store index
   * ({@link Var#index()}) to its position in {@link #list}, -1 marking a free slot.
   */
  private int[] positionKeys;

  private int[] positionValues;

  /** Lists up to this length find a variable's position by scanning {@link #list}. */
  private static final int SCAN_LIMIT = 8;

  /**
   * The position of the variable a leaf of this constraint narrowed last, or -1. A variable occurs
   * once in {@link #list}, so when the variable at this position is the changed one, {@link
   * #queueVariable} needs no lookup.
   */
  int narrowing = -1;

  /** Positions of the queued variables, a circular buffer holding each position at most once. */
  private int[] queue;

  private int queueHead;

  private int queueSize;

  private boolean[] queued;

  /** It specifies what relations is used by this constraint. */
  public byte relationType;

  /** It specifies a list of variables being summed. */
  public FloatVar[] list;

  /** It specifies a list of weights associated with the variables being summed. */
  public double[] weights;

  /** It specifies variable for the overall sum. */
  public double sum;

  Store store;

  /**
   * Whether this constraint is imposed in the store, false while it is only used inside another
   * constraint. IfThen and similar wrappers impose it at a search level, so it is trailed and the
   * constraint is nested again once that level is removed.
   */
  TimeStamp<Boolean> imposed;

  Btree linearTree;

  /**
   * Whether the weighted sum or its parts may reach the largest double over the domains at
   * construction; the bounds of the tree are then checked exactly as well.
   */
  private boolean mayOverflow;

  /**
   * For a row of decimal constants (see {@link #Linear(Store, FloatVar[], double[], String, double,
   * boolean)}): the decimal each weight stands for, by position in {@link #list}, or null when the
   * weights and the sum are exactly the decimals they stand for (the row is then as written).
   */
  protected BigDecimal[] decimalWeights;

  /** The decimal the sum stands for, with the fixed variables moved into it exactly. */
  protected BigDecimal decimalSum;

  /**
   * Whether the decimals are the exact values of the double weights and sum, taken for a row that
   * repeats a variable, whose weights add up exactly only as decimals.
   */
  private boolean exactDecimals;

  /** The doubles around the decimal of each weight, by position in list. */
  private double[] weightLow;

  private double[] weightHigh;

  /** The doubles around the decimal of the sum. */
  private double sumLow;

  private double sumHigh;

  /**
   * The variables x and y of a row w x - w y == 0 as it was given, before the fixed variables were
   * moved into the sum, or null: x and y fixed within the precision of each other and meeting are
   * equal (see {@link #fixedEqualPair()}) whatever the order in which they were fixed.
   */
  private FloatVar pairX;

  private FloatVar pairY;

  /**
   * Constructs a Linear constraint with a constant sum.
   *
   * @param store current store
   * @param list variables which are being multiplied by weights.
   * @param weights weight for each variable.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}", "{@literal !=}"
   * @param sum the sum of weighted variables.
   */
  public Linear(Store store, FloatVar[] list, double[] weights, String rel, double sum) {
    commonInitialization(store, list, weights, rel, sum, null, null);
    rememberPair(list, weights, sum);
  }

  /**
   * Constructs a Linear constraint with a constant sum whose weights and sum stand for decimal
   * constants, as written in a FlatZinc model: each double stands for the shortest decimal that
   * reads back as it ({@link Double#toString(double)}), so 0.1 stands for 1/10 and not for the
   * binary value 0.1000000000000000055... When a weight or the sum is not exactly its decimal, the
   * row is widened by its rounding error: the weight and the sum become the interval of the two
   * doubles around their decimal, so the bounds of the row enclose the decimal row and it keeps the
   * solutions of the decimal relation: 0.1 x + 0.2 y == 0.3 keeps x = y = 1, although 0.1 + 0.2 !=
   * 0.3 in doubles. The widening is one unit in the last place of each weight and of the sum. A
   * disequality prunes no value within the widening and fails on a sum that meets the widened sum
   * within the precision, like == accepts it; a strict inequality is decided on the decimals once
   * all variables are fixed. Rows whose weights and sum are their decimals (integers, short binary
   * fractions) are the same as with {@link #Linear(Store, FloatVar[], double[], String, double)}.
   *
   * @param store current store
   * @param list variables which are being multiplied by weights.
   * @param weights weight for each variable.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}", "{@literal !=}"
   * @param sum the sum of weighted variables.
   * @param decimal whether the weights and the sum stand for decimal constants.
   */
  public Linear(
      Store store, FloatVar[] list, double[] weights, String rel, double sum, boolean decimal) {
    BigDecimal[] decimals = null;
    if (decimal && weights != null) {
      decimals = new BigDecimal[weights.length];
      for (int i = 0; i < weights.length; i++) {
        decimals[i] = Double.isFinite(weights[i]) ? decimalOf(weights[i]) : BigDecimal.ZERO;
      }
    }
    commonInitialization(
        store,
        list,
        weights,
        rel,
        sum,
        decimals,
        decimal && Double.isFinite(sum) ? decimalOf(sum) : null);
    rememberPair(list, weights, sum);
  }

  /**
   * Constructs a Linear constraint with a constant sum and given decimals of its weights and sum,
   * for a copy of a row of decimal constants.
   *
   * @param store current store
   * @param list variables which are being multiplied by weights.
   * @param weights weight for each variable.
   * @param rel the relation.
   * @param sum the sum of weighted variables.
   * @param decimalWeights the decimal each weight stands for, or null.
   * @param decimalSum the decimal the sum stands for, or null.
   */
  protected Linear(
      Store store,
      FloatVar[] list,
      double[] weights,
      String rel,
      double sum,
      BigDecimal[] decimalWeights,
      BigDecimal decimalSum) {
    commonInitialization(store, list, weights, rel, sum, decimalWeights, decimalSum);
    rememberPair(list, weights, sum);
  }

  /**
   * Constructs a Linear constraint with a variable sum.
   *
   * @param store current store
   * @param list variables which are being multiplied by weights.
   * @param weights weight for each variable.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}", "{@literal !=}"
   * @param sum variable containing the sum of weighted variables.
   */
  public Linear(Store store, FloatVar[] list, double[] weights, String rel, FloatVar sum) {

    checkInputForNullness(
        new String[] {"list", "weights", "rel", "sum"},
        new Object[][] {list, {weights}, {rel}, {sum}});

    FloatVar[] all = Stream.concat(Arrays.stream(list), Stream.of(sum)).toArray(FloatVar[]::new);
    double[] allWeights =
        DoubleStream.concat(Arrays.stream(weights), DoubleStream.of(-1)).toArray();
    commonInitialization(store, all, allWeights, rel, 0, null, null);
    rememberPair(all, allWeights, 0);
  }

  /**
   * It constructs the constraint Linear.
   *
   * @param store current store
   * @param variables variables which are being multiplied by weights.
   * @param weights weight for each variable.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}"
   * @param sum variable containing the sum of weighted variables.
   */
  public Linear(
      Store store,
      List<? extends FloatVar> variables,
      List<Double> weights,
      String rel,
      double sum) {

    checkInputForNullness(
        new String[] {"variables", "weights", "rel"}, new Object[] {variables, weights, rel});
    commonInitialization(
        store,
        variables.toArray(new FloatVar[0]),
        weights.stream().mapToDouble(i -> i).toArray(),
        rel,
        sum,
        null,
        null);
    if (variables.size() == 2) {
      rememberPair(
          variables.toArray(new FloatVar[0]), new double[] {weights.get(0), weights.get(1)}, sum);
    }
  }

  private void commonInitialization(
      Store store,
      FloatVar[] list,
      double[] weights,
      String rel,
      double sum,
      BigDecimal[] decimals,
      BigDecimal decimalOfSum) {

    this.relationType = relation(rel);
    this.store = store;
    queueIndex = 1;

    checkInputForNullness("list", list);
    if (weights == null) {
      throw new IllegalArgumentException("Constraint Linear has parameter weights that is null.");
    }
    if (list.length != weights.length) {
      throw new IllegalArgumentException(
          "Constraint Linear has parameters list and weights of different length.");
    }
    for (double w : weights) {
      if (!Double.isFinite(w)) {
        throw new IllegalArgumentException(
            "Constraint Linear has weight " + w + " that is not finite.");
      }
    }
    if (!Double.isFinite(sum)) {
      throw new IllegalArgumentException(
          "Constraint Linear has sum " + sum + " that is not finite.");
    }

    if (decimals == null && repeatsVariable(list, weights)) {
      // the weights of a repeated variable may add up to a weight that is no double (and adding
      // them in doubles rounds at every step): the row keeps their exact sum and bounds it by the
      // doubles around it, like a row of decimal constants; an exact row drops the decimals again
      decimals = Arrays.stream(weights).mapToObj(Linear::exactValue).toArray(BigDecimal[]::new);
      decimalOfSum = exactValue(sum);
      exactDecimals = true;
    }

    if (decimals != null && (decimals.length != weights.length || decimalOfSum == null)) {
      throw new IllegalArgumentException(
          "Constraint Linear has decimals that do not match its weights and sum.");
    }

    numberId = idNumber.incrementAndGet();
    this.sum = sum;
    this.decimalSum = decimals == null ? null : decimalOfSum;
    imposed = new TimeStamp<>(store, false);

    Map<FloatVar, BigDecimal> decimalParameters = decimals == null ? null : new LinkedHashMap<>();
    Map<FloatVar, Double> parameters =
        buildParametersMap(list, weights, decimals, decimalParameters);
    installListAndWeights(parameters, decimalParameters);

    if (this.list.length == 0) {
      installEmptyListFallback(store);
    }
    if (this.list.length == 1) {
      installSingleVariableFallback(store);
    }

    double magnitude = Math.abs(this.sum);
    for (int i = 0; i < this.list.length; i++) {
      magnitude +=
          Math.abs(this.weights[i])
              * Math.max(Math.abs(this.list[i].min()), Math.abs(this.list[i].max()));
    }
    mayOverflow = !(magnitude < 0x1.0p1020);

    installDecimalBounds();

    VariableNode[] leafNodes = new VariableNode[this.list.length];
    nodes = new VariableNode[this.list.length];
    queue = new int[this.list.length];
    queued = new boolean[this.list.length];
    if (this.list.length > SCAN_LIMIT && Arrays.stream(this.list).allMatch(x -> x.index() >= 0)) {
      int capacity = Integer.highestOneBit(this.list.length * 4 - 1);
      positionKeys = new int[capacity];
      positionValues = new int[capacity];
      Arrays.fill(positionKeys, -1);
    }

    for (int i = 0; i < this.list.length; i++) {

      if (weightLow != null
          && (weightLow[i] != this.weights[i] || weightHigh[i] != this.weights[i])) {
        leafNodes[i] =
            new VarWeightNode(store, this.list[i], this.weights[i], weightLow[i], weightHigh[i]);
      } else if (this.weights[i] == 1) {
        leafNodes[i] = new VarNode(store, this.list[i]);
      } else {
        leafNodes[i] = new VarWeightNode(store, this.list[i], this.weights[i]);
      }
      leafNodes[i].rel = relationType;

      nodes[i] = leafNodes[i];
      leafNodes[i].owner = this;
      leafNodes[i].position = i;
      if (positionKeys != null) {
        int slot = slotOf(this.list[i].index());
        positionKeys[slot] = this.list[i].index();
        positionValues[slot] = i;
      }
    }

    Arrays.sort(leafNodes, new VarWeightComparator<>());

    RootBnode root = buildBinaryTree(leafNodes);
    linearTree = new Btree(root);

    setScope(this.list);
  }

  /**
   * Bounds each decimal weight and the decimal sum of a row of decimal constants by the doubles
   * around it, which the tree then uses in place of the weights and the sum. The row is exact
   * (decimalWeights null) when every weight and the sum are their decimals, or when the sum may
   * overflow.
   */
  private void installDecimalBounds() {
    if (decimalWeights == null) {
      return;
    }
    boolean exact = true;
    weightLow = new double[list.length];
    weightHigh = new double[list.length];
    for (int i = 0; i < list.length; i++) {
      double[] around = doublesAround(decimalWeights[i]);
      weightLow[i] = around[0];
      weightHigh[i] = around[1];
      exact &= around[0] == weights[i] && around[1] == weights[i];
    }
    double[] around = doublesAround(decimalSum);
    sumLow = around[0];
    sumHigh = around[1];
    exact &= sumLow == sum && sumHigh == sum;
    if (exact || mayOverflow) {
      decimalWeights = null;
      decimalSum = null;
      weightLow = null;
      weightHigh = null;
    }
  }

  /**
   * Returns the largest double not above the weight at position i of {@link #list}: the weight
   * itself, or for a row of decimal constants or one that repeats a variable, the double below the
   * decimal it stands for (whose double in {@link #weights} is only its nearest).
   *
   * @param i the position in list
   * @return the lower bound of the weight
   */
  public double weightLow(int i) {
    return weightLow == null ? weights[i] : weightLow[i];
  }

  /**
   * Returns the smallest double not below the weight at position i of {@link #list}.
   *
   * @param i the position in list
   * @return the upper bound of the weight
   * @see #weightLow(int)
   */
  public double weightHigh(int i) {
    return weightHigh == null ? weights[i] : weightHigh[i];
  }

  /**
   * Returns the largest double not above the sum the row stands for.
   *
   * @return the lower bound of the sum
   * @see #weightLow(int)
   */
  public double sumLow() {
    return decimalWeights == null ? sum : sumLow;
  }

  /**
   * Returns the smallest double not below the sum the row stands for.
   *
   * @return the upper bound of the sum
   * @see #weightLow(int)
   */
  public double sumHigh() {
    return decimalWeights == null ? sum : sumHigh;
  }

  /** Whether a variable takes two nonzero weights in list. */
  private static boolean repeatsVariable(FloatVar[] list, double[] weights) {
    Set<FloatVar> seen = new HashSet<>();
    for (int i = 0; i < list.length; i++) {
      if (weights[i] != 0 && !seen.add(list[i])) {
        return true;
      }
    }
    return false;
  }

  /** The largest double not above the decimal and the smallest double not below it. */
  private static double[] doublesAround(BigDecimal decimal) {
    double d = decimal.doubleValue();
    int cmp = exactValue(d).compareTo(decimal);
    return cmp == 0
        ? new double[] {d, d}
        : cmp > 0 ? new double[] {Math.nextDown(d), d} : new double[] {d, Math.nextUp(d)};
  }

  /** The shortest decimal that reads back as the double. */
  private static BigDecimal decimalOf(double value) {
    return new BigDecimal(Double.toString(value));
  }

  private Map<FloatVar, Double> buildParametersMap(
      FloatVar[] list,
      double[] weights,
      BigDecimal[] decimals,
      Map<FloatVar, BigDecimal> decimalParameters) {
    Map<FloatVar, Double> parameters = new LinkedHashMap<>();
    for (int i = 0; i < list.length; i++) {
      // a weight that is zero only in doubles stays: its decimal is not
      if (weights[i] != 0 || decimals != null && decimals[i].signum() != 0) {
        if (decimals != null && list[i].min() == list[i].max() && Double.isFinite(list[i].min())) {
          // a constant of a row of decimal constants is the decimal it stands for, like the
          // weights (a literal 0.7 among the variables of a FlatZinc row): it moves into the
          // decimal sum, and the sum is its double once all constants are in
          BigDecimal value =
              exactDecimals ? exactValue(list[i].value()) : decimalOf(list[i].value());
          decimalSum = decimalSum.subtract(decimals[i].multiply(value));
        } else if (list[i].min() == list[i].max() && foldsExactly(list[i].value(), weights[i])) {
          this.sum -= list[i].value() * weights[i];
        } else if (parameters.get(list[i]) != null) {
          Double coeff = parameters.get(list[i]);
          Double sumOfCoeff = coeff + weights[i];
          parameters.put(list[i], sumOfCoeff);
          if (decimals != null) {
            decimalParameters.put(list[i], decimalParameters.get(list[i]).add(decimals[i]));
          }
        } else {
          parameters.put(list[i], weights[i]);
          if (decimals != null) {
            decimalParameters.put(list[i], decimals[i]);
          }
        }
      }
    }
    if (decimals != null) {
      this.sum = decimalSum.doubleValue();
    }
    return parameters;
  }

  /**
   * Whether the sum minus value times weight is a double, so that the fixed variable can move into
   * the constant without rounding: a rounded constant cuts off real solutions, for example 2x - 3y
   * - z = 0 with x and y fixed then wrongly fails on a z that lies one ulp from the rounded value.
   * A fixed variable that does not fold exactly stays in the sum, whose bounds round outward.
   */
  private boolean foldsExactly(double value, double weight) {
    double product = value * weight;
    if (!Double.isFinite(product) || Math.fma(value, weight, -product) != 0) {
      return false;
    }
    // near the underflow range the error of the product rounds too, so the fused multiply-add can
    // report an inexact product exact: 0.5 * 3 MIN_VALUE rounds to 2 MIN_VALUE with an error of 0
    if (value != 0 && Math.abs(product) < 0x1.0p-960) {
      return false;
    }
    double s = this.sum - product;
    // TwoSum: the rounding error of s, zero exactly when s is the exact difference
    double bv = s - this.sum;
    double av = s - bv;
    return Double.isFinite(s) && (this.sum - av) + (-product - bv) == 0;
  }

  private void installListAndWeights(
      Map<FloatVar, Double> parameters, Map<FloatVar, BigDecimal> decimalParameters) {
    this.list = new FloatVar[parameters.size()];
    this.weights = new double[parameters.size()];
    this.decimalWeights = decimalParameters == null ? null : new BigDecimal[parameters.size()];
    int k = 0;
    for (Map.Entry<FloatVar, Double> e : parameters.entrySet()) {
      this.list[k] = e.getKey();
      this.weights[k] = e.getValue();
      if (decimalWeights != null) {
        decimalWeights[k] = decimalParameters.get(e.getKey());
      }
      k++;
    }
  }

  private void installEmptyListFallback(Store store) {
    this.list = new FloatVar[2];
    this.weights = new double[2];
    this.list[0] = new FloatVar(store, 0, 0);
    this.weights[0] = 1;
    this.list[1] = new FloatVar(store, 0, 0);
    this.weights[1] = 1;
    if (decimalWeights != null) {
      decimalWeights = new BigDecimal[] {BigDecimal.ONE, BigDecimal.ONE};
    }
    if (Math.abs(this.sum) < FloatDomain.precision()) {
      this.sum = 0;
    }
  }

  private void installSingleVariableFallback(Store store) {
    FloatVar v = this.list[0];
    double w = this.weights[0];
    this.list = new FloatVar[2];
    this.weights = new double[2];
    this.list[0] = v;
    this.weights[0] = w;
    this.list[1] = new FloatVar(store, 0, 0);
    this.weights[1] = 1;
    if (decimalWeights != null) {
      decimalWeights = new BigDecimal[] {decimalWeights[0], BigDecimal.ONE};
    }
  }

  RootBnode buildBinaryTree(BinaryNode[] nodes) {

    BinaryNode[] nextLevelNodes = new BinaryNode[nodes.length / 2 + nodes.length % 2];

    if (nodes.length > 1) {
      for (int i = 0; i < nodes.length - 1; i += 2) {
        BinaryNode parent;

        // the bounds of a node start unbounded, not at MIN_FLOAT..MAX_FLOAT: a weighted sum may
        // exceed the largest double, and a node clamped to it would prune the other children
        // from a wrong sum (x - y != 0 with y = -MAX_VALUE fixed x to 0)
        if (nodes.length == 2) {
          parent = new RootBnode(store, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY);
        } else {
          parent = new Bnode(store, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY);
        }

        parent.left = nodes[i];
        parent.right = nodes[i + 1];

        // currently sibling not used

        nodes[i].parent = parent;
        nodes[i + 1].parent = parent;

        nextLevelNodes[i / 2] = parent;
      }
      if (nodes.length % 2 == 1) {
        nextLevelNodes[nextLevelNodes.length - 1] = nextLevelNodes[0];
        nextLevelNodes[0] = nodes[nodes.length - 1];
      }

      return buildBinaryTree(nextLevelNodes);
    } else {
      // root node
      ((RootBnode) nodes[0]).val = this.sum;
      ((RootBnode) nodes[0]).low = decimalWeights == null ? this.sum : sumLow;
      ((RootBnode) nodes[0]).high = decimalWeights == null ? this.sum : sumHigh;
      ((RootBnode) nodes[0]).rel = relationType;

      return (RootBnode) nodes[0];
    }
  }

  @Override
  public void consistency(Store store) {

    // before the pruning, which may cut a point of x off y and so let the pair differ only when x
    // was fixed before y; PneqC and PneqQ fail on such a pair as well
    if (relationType == NE && fixedEqualPair()) {
      throw Store.failException;
    }

    // compute for original relation
    linearTree.root.rel = relationType;
    linearTree.root.keepStrictBound = strictOnCoarseRow(relationType);

    resyncWhenReified();
    pruneRelation();
    checkExactlyWhenOverflowing(relationType);

    checkWhenGround(relationType);

    if (relationType != EQ && entailed(relationType)) {
      removeConstraint();
    }
  }

  @Override
  public void notConsistency(Store store) {

    if (NEG_REL[relationType] == NE && fixedEqualPair()) {
      throw Store.failException;
    }

    // compute for negated original relation
    linearTree.root.rel = NEG_REL[relationType];
    linearTree.root.keepStrictBound = strictOnCoarseRow(NEG_REL[relationType]);

    resyncWhenReified();
    pruneRelation();
    checkExactlyWhenOverflowing(NEG_REL[relationType]);

    checkWhenGround(NEG_REL[relationType]);

    if (NEG_REL[relationType] != EQ && entailed(NEG_REL[relationType])) {
      removeConstraint();
    }
  }

  /**
   * Whether the tree keeps the bound of the relation. A strict relation does so on a row whose
   * every variable is a finite point or holds only floats with an ulp above the precision, some
   * variable having such floats, or whose bound has an ulp above the precision: the exact weighted
   * sum is no double in general, so the tree compares it with the bound itself and not with the
   * double next to it, which lost every sum in between (a decimal widened to a few fine floats
   * makes the row no coarse one, but the bound 2e15 + 1.25 still has an ulp of 0.25). A point whose
   * sum meets the bound is still rejected by {@link #checkStrictRelationWhenGround(byte)}. A
   * disequality on a coarse row steps over no sum either: at 2.7e16 the sum c has an ulp of 4 while
   * the exact sums lie in c..c + 1, so the step to c + 4 failed a box whose other points are
   * solutions. A row within the precision is pruned as before.
   */
  private boolean strictOnCoarseRow(byte rel) {
    if (rel == NE) {
      return coarseRow();
    }
    if (rel != LT && rel != GT) {
      return false;
    }
    double bound = rel == LT ? linearTree.root.high : linearTree.root.low;
    return coarseRow() || Double.isFinite(bound) && Math.ulp(bound) > FloatDomain.precision();
  }

  private boolean coarseRow() {
    boolean any = false;
    for (FloatVar x : list) {
      double min = x.min();
      double max = x.max();
      if (!Double.isFinite(min) || !Double.isFinite(max)) {
        return false;
      }
      boolean coarse = coarse(min, max);
      if (min != max && !coarse) {
        return false;
      }
      any |= coarse;
    }
    return any;
  }

  // whether every float of min..max, which holds no 0, has an ulp above the precision
  private static boolean coarse(double min, double max) {
    if (min <= 0.0 && max >= 0.0) {
      return false;
    }
    return Math.ulp(min > 0.0 ? min : -max) > FloatDomain.precision();
  }

  /**
   * Checks the relation exactly once all variables are fixed: a disequality on a coarse row only on
   * an exact tie, otherwise as {@link #checkStrictRelationWhenGround(byte)}.
   *
   * @param rel the relation that must hold.
   */
  private void checkWhenGround(byte rel) {
    if (rel == NE && coarseRow()) {
      failOnExactTie();
    } else {
      checkStrictRelationWhenGround(rel);
    }
  }

  /**
   * Fails a disequality on a coarse row only where its exact weighted sum, all variables fixed,
   * meets the sum: the floats of such a row differ beyond the precision, so the equality within the
   * precision (see {@link #equalWithinPrecision()}) failed boxes in which every point satisfies the
   * disequality.
   */
  private void failOnExactTie() {
    Integer comparison = decimalWeights != null ? compareDecimalsWhenGround() : compareWhenGround();
    if (comparison != null && comparison == 0) {
      throw Store.failException;
    }
  }

  /**
   * Checks a strict relation exactly once all variables are fixed. The bounds of the tree are
   * rounded outward, so a weighted sum equal to sum keeps a bound on the right side of sum and a
   * strict relation (or disequality) would accept it.
   *
   * @param rel the relation that must hold.
   */
  private void checkStrictRelationWhenGround(byte rel) {

    if (decimalWeights != null) {
      if ((rel == NE && equalWithinPrecision()) || (sumNextToZero() && entailed(NEG_REL[rel]))) {
        throw Store.failException;
      }
      if ((rel == LT || rel == GT) && !holdsOnDecimalsWhenGround(rel)) {
        throw Store.failException;
      }
      return;
    }

    // the equality holds on a sum within the precision of sum (satisfied() of == and notSatisfied()
    // of !=), so the disequality fails there: under a reification rewritten to the disequality it
    // was not asked again and a box on which == holds was accepted with the reification false
    if (rel == NE && equalWithinPrecision()) {
      throw Store.failException;
    }

    if (rel != LT && rel != GT && rel != NE) {
      return;
    }

    Integer comparison = compareWhenGround();
    if (comparison == null) {
      return;
    }
    boolean holds =
        switch (rel) {
          case LT -> comparison < 0;
          case GT -> comparison > 0;
          default -> comparison != 0;
        };
    if (!holds) {
      throw Store.failException;
    }
  }

  /**
   * Whether the equality holds within the precision, so that the disequality fails: on a weighted
   * sum within the precision that meets the sum, or, for w x - w y == 0, on x and y fixed within
   * the precision of each other whose domains meet (see {@link #fixedEqualPair()}).
   */
  private boolean equalWithinPrecision() {
    return entailed(EQ) || fixedEqualPair();
  }

  // records x and y of a row w x - w y == 0 as given, before commonInitialization folded the fixed
  // variables into the sum
  private void rememberPair(FloatVar[] given, double[] w, double c) {
    if (given != null
        && w != null
        && given.length == 2
        && w.length == 2
        && w[0] == -w[1]
        && w[0] != 0
        && c == 0) {
      pairX = given[0];
      pairY = given[1];
    }
  }

  /**
   * Gives a copy the pair of the constraint copied, or none when it has none: the copy is built
   * from the variables that were not folded into the sum, on which its constructor may see a pair
   * that the row as given was not ({@code 2 x - 2 y + z == 0} with z fixed to 0). A variable of the
   * scope is mapped, and one folded into the sum, a point, becomes a point of the target store,
   * since the map holds only the scope.
   *
   * @param original the constraint copied
   * @param map the map of the variables
   */
  protected void keepPair(Linear original, VarMap map) {
    pairX = original.pairX == null ? null : original.mapped(original.pairX, map);
    pairY = original.pairY == null ? null : original.mapped(original.pairY, map);
  }

  private FloatVar mapped(FloatVar v, VarMap map) {
    for (FloatVar x : list) {
      if (x == v) {
        return map.get(v);
      }
    }
    return new FloatVar(map.target(), v.min(), v.max());
  }

  /**
   * Whether the row is w x - w y == 0 with x and y fixed within the precision of each other, as
   * PneqQ takes them, and with domains that meet, so that the equality does not fail on them: x = y
   * fixes both within the precision, while the bounds of w x - w y then lie up to 2 |w| times the
   * precision apart, and x - y != 0 accepted them. The tolerance is the precision itself, whatever
   * w, and the test is on x and y as given, so a variable fixed to a point before the row was
   * posted and folded into its sum gives the same answer as one fixed after.
   */
  private boolean fixedEqualPair() {
    if (pairX == null) {
      return false;
    }
    FloatVar p = pairX;
    FloatVar q = pairY;
    return p.singleton()
        && q.singleton()
        && p.domain.isIntersecting(q.domain)
        && Math.abs(p.min() - q.max()) <= FloatDomain.precision()
        && Math.abs(p.max() - q.min()) <= FloatDomain.precision();
  }

  /**
   * Fails when the relation is violated on the exact bounds of the weighted sum, for a constraint
   * whose sum may leave the range of doubles. A product or partial sum beyond the largest double is
   * bounded by plus or minus MAX_VALUE or infinity on that side, so the tree cannot refute a box
   * whose exact sum lies far beyond it: 1e301 x + 8e270 y == -4e301 accepted x = -1e150, y = 2e37
   * although the sum is about -1e451.
   *
   * @param rel the relation that must hold.
   */
  private void checkExactlyWhenOverflowing(byte rel) {
    if (mayOverflow && exactlyEntailed(NEG_REL[rel])) {
      throw Store.failException;
    }
  }

  /**
   * Whether the relation holds on the exact bounds of the weighted sum over the domains.
   *
   * @param rel the relation.
   * @return whether it holds for all values in the domains; false when a bound is not finite.
   */
  private boolean exactlyEntailed(byte rel) {

    BigDecimal lb = BigDecimal.ZERO;
    BigDecimal ub = BigDecimal.ZERO;
    for (int i = 0; i < list.length; i++) {
      double min = list[i].min();
      double max = list[i].max();
      if (!Double.isFinite(min) || !Double.isFinite(max)) {
        return false;
      }
      BigDecimal w = exactValue(weights[i]);
      BigDecimal a = exactValue(min).multiply(w);
      BigDecimal b = exactValue(max).multiply(w);
      boolean ordered = a.compareTo(b) <= 0;
      lb = lb.add(ordered ? a : b);
      ub = ub.add(ordered ? b : a);
    }
    BigDecimal value = exactValue(sum);
    int lbCmp = lb.compareTo(value);
    int ubCmp = ub.compareTo(value);
    return switch (rel) {
      case EQ -> lbCmp == 0 && ubCmp == 0;
      case LT -> ubCmp < 0;
      case LE -> ubCmp <= 0;
      case GT -> lbCmp > 0;
      case GE -> lbCmp >= 0;
      default -> lbCmp > 0 || ubCmp < 0;
    };
  }

  /**
   * Compares the weighted sum with sum exactly when all variables are fixed.
   *
   * @return the sign of the weighted sum minus sum, or null if a variable is not fixed.
   */
  private Integer compareWhenGround() {

    BigDecimal total = BigDecimal.ZERO;
    for (int i = 0; i < list.length; i++) {
      double value = list[i].min();
      if (value != list[i].max() || !Double.isFinite(value)) {
        return null;
      }
      total = total.add(exactValue(value).multiply(exactValue(weights[i])));
    }
    return total.compareTo(exactValue(sum));
  }

  /**
   * Compares the weighted sum of the decimals with the decimal sum when all variables are fixed.
   *
   * @return the sign of the decimal weighted sum minus the decimal sum, or null if a variable is
   *     not fixed.
   */
  private Integer compareDecimalsWhenGround() {

    BigDecimal total = BigDecimal.ZERO;
    for (int i = 0; i < list.length; i++) {
      double value = list[i].min();
      if (value != list[i].max() || !Double.isFinite(value)) {
        return null;
      }
      total = total.add(exactValue(value).multiply(decimalWeights[i]));
    }
    return total.compareTo(decimalSum);
  }

  /** Whether the strict relation holds on the decimals, or some variable is not fixed. */
  private boolean holdsOnDecimalsWhenGround(byte rel) {
    Integer comparison = compareDecimalsWhenGround();
    return comparison == null || (rel == LT ? comparison < 0 : comparison > 0);
  }

  /**
   * Under Reified, Xor, Implies and the other wrappers the tree is not kept up to date: some
   * wrappers do not forward queueVariable, and changes queued at one level can be consumed at a
   * deeper one and lost on backtracking. So all variables are queued again before pruning.
   */
  /**
   * Tells whether the constraint is used inside another constraint (Reified, Xor, Not, Implies,
   * IfThen, ...) rather than imposed in the store at the current level.
   *
   * @return true if the constraint is not imposed at the current level.
   */
  private boolean reified() {
    return imposed.pointer4Last < 0 || !imposed.value();
  }

  private void resyncWhenReified() {
    if (reified()) {
      for (int i = 0; i < list.length; i++) {
        enqueue(i);
      }
    }
  }

  private static BigDecimal exactValue(double value) {
    return new BigDecimal(value); // NOSONAR the exact binary value is intended, not the decimal one
  }

  private void pruneRelation() {

    while (queueSize > 0) {
      // propagate changes in FDV's and prune
      int i = queue[queueHead];
      queueHead = queueHead + 1 == queue.length ? 0 : queueHead + 1;
      queueSize--;
      queued[i] = false;

      nodes[i].propagateAndPrune();
    }
  }

  private void enqueue(int i) {
    if (!queued[i]) {
      queued[i] = true;
      int tail = queueHead + queueSize;
      queue[tail >= queue.length ? tail - queue.length : tail] = i;
      queueSize++;
    }
  }

  /**
   * The slot of a store index in the position table: its own slot, or the free one it would take.
   */
  private int slotOf(int key) {
    int mask = positionKeys.length - 1;
    int slot = (key * 0x9E3779B9) >>> 7 & mask;
    while (positionKeys[slot] != -1 && positionKeys[slot] != key) {
      slot = (slot + 1) & mask;
    }
    return slot;
  }

  private int positionOf(Var v) {
    if (positionKeys != null) {
      int slot = slotOf(v.index());
      return positionKeys[slot] == -1 || list[positionValues[slot]] != v
          ? -1
          : positionValues[slot];
    }
    for (int i = 0; i < list.length; i++) {
      if (list[i] == v) {
        return i;
      }
    }
    return -1;
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  protected int getDefaultNotConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  public void impose(Store store) {

    if (imposed.pointer4Last < 0) {
      // made above the root, and that level removed: the flag lost its first value with it, and a
      // flag made now is false again once this level is removed
      imposed = new TimeStamp<>(store, true);
    } else {
      imposed.update(true);
    }
    super.impose(store);
  }

  @Override
  public void queueVariable(int level, Var v) {
    int i = narrowing;
    if (i < 0 || list[i] != v) {
      i = positionOf(v);
    }
    if (i >= 0) {
      enqueue(i);
    }
  }

  /**
   * Checks entailment of a relation. The bounds of the weighted sum are computed from the domains:
   * under a wrapper the tree may be stale (see {@link #resyncWhenReified()}), and the lookahead
   * bounds of a node are not updated when its pruned bounds do not tighten.
   *
   * @param rel the relation type to check entailment for.
   * @return whether the relation holds for all values in the domains.
   */
  private boolean checkReifiedEntailment(byte rel) {

    if (decimalWeights != null) {
      if (rel == LT || rel == GT) {
        Integer comparison = compareDecimalsWhenGround();
        if (comparison != null) {
          return rel == LT ? comparison < 0 : comparison > 0;
        }
      }
      return entailedOrEqualWhenFixed(rel, true);
    }

    if (rel == LT || rel == GT || rel == NE) {
      Integer comparison = compareWhenGround();
      if (comparison != null) {
        return switch (rel) {
          case LT -> comparison < 0;
          case GT -> comparison > 0;
          default -> comparison != 0;
        };
      }
    }

    return entailedOrEqualWhenFixed(rel, false);
  }

  /**
   * Whether the relation holds for satisfied() or notSatisfied() (see {@link #entailed(byte,
   * boolean)}), where the equality w x - w y == 0 holds and the disequality does not on x and y
   * fixed within the precision of each other (see {@link #fixedEqualPair()}).
   */
  private boolean entailedOrEqualWhenFixed(byte rel, boolean reported) {
    if ((rel == EQ || rel == NE) && fixedEqualPair()) {
      // the equality holds, so the disequality is not entailed
      return rel == EQ;
    }
    return entailed(rel, reported);
  }

  @Override
  public boolean satisfied() {
    return checkReifiedEntailment(relationType);
  }

  @Override
  public boolean notSatisfied() {
    return checkReifiedEntailment(NEG_REL[relationType]);
  }

  /**
   * Whether the relation holds over the bounds of the weighted sum, computed from the domains with
   * outward rounding. The lookahead bounds of the tree are not used: a node keeps them only when
   * its pruned bounds tighten, so they can lag behind the domains.
   */
  private boolean entailed(byte rel) {
    return entailed(rel, false);
  }

  /**
   * Whether the relation holds over the bounds of the weighted sum (see {@link #entailed(byte)});
   * reported for satisfied() or notSatisfied(), an equality with a decimal next to zero holds only
   * on a box without zero.
   *
   * @param rel the relation.
   * @param reported whether satisfied() or notSatisfied() asks.
   * @return whether the relation holds for all values in the domains.
   */
  private boolean entailed(byte rel, boolean reported) {

    if (mayOverflow) {
      return exactlyEntailed(rel);
    }
    double lb = 0;
    double ub = 0;
    for (int i = 0; i < list.length; i++) {
      double wMin = weightLow == null ? weights[i] : weightLow[i];
      double wMax = weightHigh == null ? weights[i] : weightHigh[i];
      FloatDomain term = FloatDomain.mulBounds(list[i].min(), list[i].max(), wMin, wMax);
      FloatDomain total = FloatDomain.addBounds(lb, ub, term.min(), term.max());
      lb = total.min();
      ub = total.max();
    }
    if (decimalWeights == null) {
      return entailed(rel, lb, ub, sum, sum);
    }
    if (sumNextToZero()) {
      int side = sideOfNonzeroDecimalSum(lb, ub);
      if (side != 0) {
        return switch (rel) {
          case EQ -> false;
          case NE -> true;
          case LT, LE -> side < 0;
          default -> side > 0;
        };
      }
      boolean positive = decimalSum.signum() > 0;
      if (rel == EQ && (lb < sumLow || ub > sumHigh)) {
        // a box within the precision beyond the doubles around the decimal holds zero and may
        // hold values of the other sign, which differ from the decimal: the disequality must not
        // fail there
        return false;
      }
      if (reported && rel == EQ && (positive ? lb <= 0 : ub >= 0)) {
        // a box within the precision that ends at zero is equal to the decimal only up to zero:
        // a reification or a constraint that reports itself satisfied is dropped, and zero then
        // goes unchecked; the disequality still fails on such a box, as on any box within the
        // precision of the decimal
        return false;
      }
    }
    return entailed(rel, lb, ub, sumLow, sumHigh);
  }

  /** Whether the doubles around the nonzero decimal sum of a row of decimal constants hold zero. */
  private boolean sumNextToZero() {
    return decimalSum.signum() != 0 && (sumLow == 0 || sumHigh == 0);
  }

  /**
   * The side of a nonzero decimal sum on which the weighted sum lies for every value of the
   * domains, when the sign tells it: -1 when the weighted sum is at most zero and the decimal sum
   * positive, 1 when it is at least zero and the decimal sum negative, else 0. The doubles around a
   * decimal next to zero (4.9e-324 lies between 0.0 and the smallest double) hold zero, which is
   * not the decimal: x &lt;= -5.0e-324, x == 5.0e-324 and not x != 5.0e-324 do not hold for x =
   * 0.0, while the doubles around the decimal still bound the row.
   */
  private int sideOfNonzeroDecimalSum(double lb, double ub) {
    int sign = decimalSum.signum();
    if (sign > 0 && ub <= 0) {
      return -1;
    }
    if (sign < 0 && lb >= 0) {
      return 1;
    }
    return 0;
  }

  /**
   * Whether the relation holds for every weighted sum in lb..ub and every sum in low..high (the
   * sum, or the doubles around the decimal sum of a row of decimal constants); an equality holds on
   * a weighted sum within the precision that meets low..high.
   */
  private boolean entailed(byte rel, double lb, double ub, double low, double high) {

    switch (rel) {
      case EQ:
        FloatInterval rootInterval = new FloatInterval(lb, ub);

        if (rootInterval.singleton() && lb <= high && low <= ub) {
          return true;
        }
        break;
      case LT:
        if (ub < low) {
          return true;
        }
        break;
      case LE:
        if (ub <= low) {
          return true;
        }
        break;
      case NE:
        if (lb > high || ub < low) {
          return true;
        }
        break;
      case GT:
        if (lb > high) {
          return true;
        }
        break;
      case GE:
        if (lb >= high) {
          return true;
        }
        break;
      default:
        break;
    }

    return false;
  }

  /**
   * Converts a string relation to a byte code.
   *
   * @param r the relation string (e.g., {@code "=="}, {@code "<"}, {@code "<="}, {@code "!="},
   *     {@code ">"}, {@code ">="})
   * @return the byte code representing the relation
   */
  public byte relation(String r) {
    switch (r) {
      case "==", "=" -> {
        return EQ;
      }
      case "<" -> {
        return LT;
      }
      case "<=", "=<" -> {
        return LE;
      }
      case "!=" -> {
        return NE;
      }
      case ">" -> {
        return GT;
      }
      case ">=", "=>" -> {
        return GE;
      }
      case null, default ->
          throw new IllegalArgumentException(
              "Wrong relation symbol in Linear constraint " + r + ".");
    }
  }

  /**
   * Converts the relation byte code to a string representation.
   *
   * @return the string representation of the relation
   */
  public String rel2String() {
    return switch (relationType) {
      case EQ -> "==";
      case LT -> "<";
      case LE -> "<=";
      case NE -> "!=";
      case GT -> ">";
      case GE -> ">=";
      default -> "?";
    };
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());
    result.append(" : Linear( [ ");

    for (int i = 0; i < list.length; i++) {
      result.append(list[i]);
      if (i < list.length - 1) {
        result.append(", ");
      }
    }
    result.append("], [");

    for (int i = 0; i < weights.length; i++) {
      result.append(weights[i]);
      if (i < weights.length - 1) {
        result.append(", ");
      }
    }

    result.append("], ").append(rel2String()).append(", ").append(sum).append(" )");

    return result.toString();
  }

  static class VarWeightComparator<T extends VariableNode> implements Comparator<T>, Serializable {

    VarWeightComparator() {}

    public int compare(T o1, T o2) {
      return Double.compare(weightedWidth(o1), weightedWidth(o2));
    }

    private static double weightedWidth(VariableNode node) {
      double width = node.max() - node.min();
      return node instanceof VarNode ? width : width * ((VarWeightNode) node).weight;
    }
  }
}
