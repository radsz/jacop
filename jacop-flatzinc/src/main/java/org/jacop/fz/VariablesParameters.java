/*
 * VariablesParameters.java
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

package org.jacop.fz;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.XeqY;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.SmallDenseDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.constraints.Support;
import org.jacop.set.constraints.AeqB;
import org.jacop.set.constraints.AeqS;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetVar;

/**
 * Handles variables and parameters parsing for FlatZinc models.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class VariablesParameters implements ParserTreeConstants {

  public static final double MIN_FLOAT = -1e150;
  // for variables
  public static final double MAX_FLOAT = 1e150;
  // if they are not in interval
  // IntDomain.MIN_INT..IntDomainMaxInt raise Arithmetic
  // exception
  public static final int MIN_INT = IntDomain.MIN_INT;
  public static final int MAX_INT = IntDomain.MAX_INT;
  static final boolean INTERVAL = false; // selection of interval or dense, if possible, domain
  static final boolean CHECK_BOUNDS = false; // whether to check bounds of IntVar before creation;
  private static final String OUTPUT_ARRAY = "output_array";
  Tables dictionary;
  int lowInterval;
  // the last interval read when it was narrowed to JaCoP's range, or null
  private ASTIntTiExprTail clampedInterval;
  // the narrowing of a declared domain {a, b, ...} with values beyond the range, without its ident
  private Tables.ClampedDomain clampedList;
  // the declared domain {a, b, ...} before narrowIntList left out the values beyond the range
  private ArrayList<Integer> declaredIntList;
  // the type of the variable or array of variables being declared
  private int declaredType;
  int highInterval;
  double lowFloatInterval;
  double highFloatInterval;

  ArrayList<Integer> intList;
  IntervalDomain rangeDomain;
  HashSet<String> annotations;
  ArrayList<IntDomain> indexBounds;

  int numberBooleanVariables;
  int numberFloatVariables;
  int numberSetVariables;

  Options options;

  /** It constructs variables parameters. */
  public VariablesParameters() {
    // Default constructor; fields are initialized by setters and initContext.
  }

  void setOptions(Options options) {
    this.options = options;
  }

  /**
   * Initializes the dictionary and annotations for a generation method.
   *
   * @param table the table to use as dictionary
   */
  private void initContext(Tables table) {
    dictionary = table;
    annotations = new HashSet<>();
  }

  /**
   * Validates and adjusts float interval bounds, printing warnings if they exceed MIN_FLOAT or
   * MAX_FLOAT.
   *
   * @param ident the variable identifier for error messages
   * @param varKind the kind of variable (e.g., "float variable" or "array float variable")
   */
  private void validateFloatInterval(String ident, String varKind) {
    if (lowFloatInterval > highFloatInterval) {
      throw Store.failException;
    }
    if (lowFloatInterval < MIN_FLOAT) {
      FzConsole.printlnWarningErr(
          "Minimal value for " + varKind + " " + ident + " too low; changed to " + MIN_FLOAT);
      lowFloatInterval = MIN_FLOAT;
      dictionary.noteNarrowedFloatDomain();
    }
    if (highFloatInterval > MAX_FLOAT) {
      FzConsole.printlnWarningErr(
          "Maximal value for " + varKind + " " + ident + " too high; changed to " + MAX_FLOAT);
      highFloatInterval = MAX_FLOAT;
      dictionary.noteNarrowedFloatDomain();
    }
    if (lowFloatInterval > highFloatInterval) {
      // the whole domain is beyond JaCoP's float range: no value of it remains
      throw Store.failException;
    }
  }

  /**
   * Widens the bounds of a float variable whose bounds MiniZinc computed, by the float precision.
   * MiniZinc evaluates such a bound in double arithmetic and prints it as a decimal, so the exact
   * value of the defining expression can lie just outside it: for b = 1.0 + 0.1 * i with i in 1..5
   * it writes 1.1..1.5, but 1.0 + 0.1 * 1 is below the double 1.1, and sound propagation then
   * removes i = 1. A bound that is exact in binary (such as 1.5) is kept, and so is a bound next to
   * one: MiniZinc writes a strict bound x &gt; c (from x != c or x &gt; c) as the double after c,
   * such as 4.940656458412465e-324 for x &gt; 0, and widening it gave x = c back.
   */
  private void widenComputedFloatBounds() {
    if (lowFloatInterval == highFloatInterval) {
      return;
    }
    if (!isShortDecimal(lowFloatInterval)
        && !isShortDecimal(Math.nextDown(lowFloatInterval))
        && lowFloatInterval > MIN_FLOAT) {
      lowFloatInterval =
          Math.max(MIN_FLOAT, lowFloatInterval - FloatDomain.epsilon(lowFloatInterval));
    }
    if (!isShortDecimal(highFloatInterval)
        && !isShortDecimal(Math.nextUp(highFloatInterval))
        && highFloatInterval < MAX_FLOAT) {
      highFloatInterval =
          Math.min(MAX_FLOAT, highFloatInterval + FloatDomain.epsilon(highFloatInterval));
    }
  }

  /**
   * Widens the declared bounds of a float variable that are not exactly the decimals written, such
   * as 2.1, to the doubles on the outer side of their decimals: the double 2.1 is above 2.1, so x +
   * 0.1 = y with x = 2 and y declared in 2.1..3.0 lost its solution in float rows that keep the
   * solutions of the decimal relation. A bound that is its decimal is kept, and so is a bound next
   * to one, which stands for a strict bound (see {@link #widenComputedFloatBounds()}). A single
   * value becomes the doubles next to it, which hold its decimal and print as it.
   */
  private void widenDecimalFloatBounds() {
    if (lowFloatInterval == highFloatInterval) {
      if (!isShortDecimal(lowFloatInterval) && Math.abs(lowFloatInterval) < MAX_FLOAT) {
        lowFloatInterval = Math.nextDown(lowFloatInterval);
        highFloatInterval = Math.nextUp(highFloatInterval);
      }
      return;
    }
    if (!isShortDecimal(lowFloatInterval)
        && !isShortDecimal(Math.nextDown(lowFloatInterval))
        && new BigDecimal(lowFloatInterval) // NOSONAR the exact binary value is intended
                .compareTo(new BigDecimal(Double.toString(lowFloatInterval)))
            > 0) {
      lowFloatInterval = Math.max(MIN_FLOAT, Math.nextDown(lowFloatInterval));
    }
    if (!isShortDecimal(highFloatInterval)
        && !isShortDecimal(Math.nextUp(highFloatInterval))
        && new BigDecimal(highFloatInterval) // NOSONAR the exact binary value is intended
                .compareTo(new BigDecimal(Double.toString(highFloatInterval)))
            < 0) {
      highFloatInterval = Math.min(MAX_FLOAT, Math.nextUp(highFloatInterval));
    }
  }

  // a declared value +-4.9e-324 is widened to the doubles next to it, which also hold zero: the
  // decimal row of the value excludes zero, which is not the decimal
  private void poseNextToZeroValue(Store store, FloatVar v, double value) {
    if (Support.nextToZero(value)) {
      pose(store, Support.decimalEquality(v, value));
    }
  }

  private static boolean isShortDecimal(double d) {
    BigDecimal exact = new BigDecimal(d); // NOSONAR the exact binary value is intended
    return exact.compareTo(new BigDecimal(Double.toString(d))) == 0;
  }

  /**
   * Extracts and validates an integer interval from an AST node, storing the result in
   * lowInterval/highInterval.
   *
   * @param tail the AST node containing interval bounds
   */
  private void extractIntInterval(ASTIntTiExprTail tail) {
    lowInterval = tail.getLow();
    highInterval = tail.getHigh();
    clampedInterval = tail.getClamped() != null ? tail : null;
    if (CHECK_BOUNDS && (lowInterval < IntDomain.MIN_INT || highInterval > IntDomain.MAX_INT)) {
      throw new ArithmeticException(
          "Too large bounds on intervals " + lowInterval + ".." + highInterval);
    }
  }

  /**
   * Leaves out of the domain {a, b, ...} of an integer variable the values beyond JaCoP's integer
   * range, as a declared interval is narrowed to it, and notes the narrowing.
   */
  private void narrowIntList() {
    ArrayList<Integer> within = new ArrayList<>();
    for (Integer e : intList) {
      if (e >= IntDomain.MIN_INT && e <= IntDomain.MAX_INT) {
        within.add(e);
      }
    }
    if (within.isEmpty()) {
      throw new ArithmeticException(
          "domain "
              + intList
              + " lies outside the integer range "
              + IntDomain.MIN_INT
              + ".."
              + IntDomain.MAX_INT
              + " supported by JaCoP");
    }
    if (within.size() < intList.size()) {
      int low = intList.stream().mapToInt(Integer::intValue).min().getAsInt();
      int high = intList.stream().mapToInt(Integer::intValue).max().getAsInt();
      clampedList =
          new Tables.ClampedDomain(
              null,
              low + ".." + high,
              low < IntDomain.MIN_INT,
              high > IntDomain.MAX_INT,
              false,
              true);
      declaredIntList = intList;
      intList = within;
    }
  }

  // a set variable declared over an interval beyond JaCoP's range has lost those elements
  private void noteNarrowedSetDomain(int type) {
    boolean set = type == 4 || type == 5 || type == 6 || type == 7 || type == 10;
    if (set && (clampedList != null || clampedInterval != null)) {
      dictionary.noteNarrowedSetDomain();
    }
  }

  // whether the declared domain of the variable being read holds v, a value beyond JaCoP's integer
  // range: it is declared without bounds, or with bounds narrowed to the range on v's side
  private boolean declaredBeyondRange(long v) {
    if (declaredType == 0 || declaredType == 4) {
      return true;
    }
    boolean high = v > IntDomain.MAX_INT;
    if (clampedInterval != null
        && (high ? clampedInterval.highClamped() : clampedInterval.lowClamped())) {
      return true;
    }
    return clampedList != null && (high ? clampedList.high() : clampedList.low());
  }

  // a bound of the declared interval as it was written, before it was narrowed to JaCoP's range
  // (within the int range of the constants an element of an initialised array can hold): such a
  // constant lies within the declared domain although it lies beyond the range
  private int declaredBound(boolean high) {
    if (clampedInterval == null
        || !(high ? clampedInterval.highClamped() : clampedInterval.lowClamped())) {
      return high ? highInterval : lowInterval;
    }
    BigInteger b = Parser.bigLiteral(clampedInterval.getClamped().split("\\.\\.")[high ? 1 : 0]);
    return b.max(BigInteger.valueOf(Integer.MIN_VALUE))
        .min(BigInteger.valueOf(Integer.MAX_VALUE))
        .intValue();
  }

  // an initial value (or element of a set value) beyond JaCoP's integer range fails the
  // declaration that holds it, because of the range and not of the model: it is noted before it is
  // imposed, so that the failure proves no unsatisfiability
  private void noteInitialValue(long min, long max) {
    if ((min < IntDomain.MIN_INT && declaredBeyondRange(min))
        || (max > IntDomain.MAX_INT && declaredBeyondRange(max))) {
      dictionary.noteInitialValueBeyondRange();
    }
  }

  private void noteInitialValue(IntVar v) {
    noteInitialValue(v.min(), v.max());
  }

  private void noteInitialValue(IntDomain set) {
    if (!set.isEmpty()) {
      noteInitialValue(set.min(), set.max());
    }
  }

  private void noteInitialValue(SetVar v) {
    noteInitialValue(v.dom().lub());
  }

  // the same for a float beyond JaCoP's float range, given to a variable declared without bounds
  private void noteInitialValue(double min, double max) {
    if (declaredType == 8 && (min < MIN_FLOAT || max > MAX_FLOAT)) {
      dictionary.noteNarrowedFloatDomain();
    }
  }

  private void noteClampedDomain(String ident) {
    if (clampedList != null) {
      dictionary.noteClampedDomain(
          new Tables.ClampedDomain(
              ident, clampedList.declared(), clampedList.low(), clampedList.high(), false, true));
    }
    if (clampedInterval != null) {
      dictionary.noteClampedDomain(
          new Tables.ClampedDomain(
              ident,
              clampedInterval.getClamped(),
              clampedInterval.lowClamped(),
              clampedInterval.highClamped(),
              false,
              false));
    }
  }

  /**
   * Extracts and validates an integer list from an AST node, storing the result in intList.
   *
   * @param intLiterals the AST node containing the list of integers
   */
  private void extractIntList(ASTIntLiterals intLiterals) {
    intList = intLiterals.getList();
    if (CHECK_BOUNDS) {
      for (Integer e : intList) {
        if (e < IntDomain.MIN_INT || e > IntDomain.MAX_INT) {
          throw new ArithmeticException("Too large element in set " + e);
        }
      }
    }
  }

  /**
   * It generates a parameter from a given node and stores information about it in the table.
   *
   * @param node the node from which the parameter is being generated.
   * @param table the table where the parameters are being stored.
   */
  void generateParameters(SimpleNode node, Tables table) {

    initContext(table);
    declaredOnce(node, table);

    int type = getType(node);

    int initChild = getAnnotations(node, 1);

    String ident;
    int val;
    IntDomain setValue;
    switch (type) {
      case 0: // int
      case 1: // int interval
      case 2: // int list
      case 3: // bool
        ident = ((ASTVarDeclItem) node).getIdent();
        val = getScalarFlatExpr(node, initChild);
        table.addInt(ident, val);
        break;
      case 4: // set int
      case 5: // set interval
      case 6: // set list
      case 7: // bool set
      case 10: // range set
        ident = ((ASTVarDeclItem) node).getIdent();
        setValue = getSetLiteral(node, initChild);
        table.addSet(ident, setValue);
        break;
      case 8: // float
        ident = ((ASTVarDeclItem) node).getIdent();
        double valFloat = getScalarFlatExprFloat(node, initChild);
        table.addFloat(ident, valFloat);
        break;
      default:
        throw new IllegalArgumentException("Not supported type in parameter; compilation aborted.");
    }
  }

  void generateVariables(SimpleNode node, Tables table, Store store) {

    initContext(table);
    declaredOnce(node, table);
    boolean outputVar = false;

    int type = getType(node);
    declaredType = type;
    int initChild = getAnnotations(node, 1);
    noteClampedDomain(((ASTVarDeclItem) node).getIdent());
    noteNarrowedSetDomain(type);

    if (annotations.contains("output_var")) {
      outputVar = true;
    }

    String ident;
    IntVar varInt;
    SetVar varSet;
    FloatVar varFloat;

    switch (type) {
      case 0: // int
        ident = ((ASTVarDeclItem) node).getIdent();
        varInt = new IntVar(store, ident, MIN_INT, MAX_INT);
        initAndRegisterIntVar(store, ident, varInt, node, initChild, table, outputVar);
        if (table.getVariable(ident) == varInt
            && !(varInt.singleton()
                && initChild < node.jjtGetNumChildren()
                && constant_int(node, initChild))) {
          // an unbounded declaration is narrowed to JaCoP's range too, also when it is declared
          // equal to a variable that the narrowing left a single value
          dictionary.noteUnboundedDomain(ident);
          List<IntVar[]> equal = dictionary.declaredEqualities();
          if (!equal.isEmpty() && equal.getLast()[0] == varInt) {
            dictionary.noteUnboundedEqualTo(ident, varInt, equal.getLast()[1]);
          }
        }
        break;
      case 1: // int interval
        generateIntIntervalVariable(store, node, initChild, table, outputVar);
        break;
      case 2: // int list
        generateIntListVariable(store, node, initChild, table, outputVar);
        break;
      case 3: // bool
        ident = ((ASTVarDeclItem) node).getIdent();
        varInt = new BooleanVar(store, ident);
        initAndRegisterIntVar(store, ident, varInt, node, initChild, table, outputVar);
        numberBooleanVariables++;
        break;
      case 4: // set int
        ident = ((ASTVarDeclItem) node).getIdent();
        if (initChild >= node.jjtGetNumChildren()) {
          // the elements beyond JaCoP's range are cut off, as for var int
          dictionary.noteUnboundedDomain(ident);
          dictionary.noteNarrowedSetDomain();
        }
        varSet = new SetVar(store, ident, new BoundSetDomain(MIN_INT, MAX_INT));
        initAndRegisterSetVar(store, ident, varSet, node, initChild, table, outputVar);
        break;
      case 5: // set interval
        ident = ((ASTVarDeclItem) node).getIdent();
        if (lowInterval > highInterval) {
          varSet = new SetVar(store, ident, new BoundSetDomain());
        } else {
          varSet =
              new SetVar(
                  store,
                  ident,
                  new BoundSetDomain(
                      new IntervalDomain(), new IntervalDomain(lowInterval, highInterval)));
        }
        initAndRegisterSetVar(store, ident, varSet, node, initChild, table, outputVar);
        break;
      case 6: // set list
        ident = ((ASTVarDeclItem) node).getIdent();
        SetDomain dom = new BoundSetDomain();
        for (Integer e : intList) {
          dom.addDom(e, e);
        }
        varSet = new SetVar(store, ident, dom);
        initAndRegisterSetVar(store, ident, varSet, node, initChild, table, outputVar);
        break;
      case 10: // range set
        ident = ((ASTVarDeclItem) node).getIdent();
        varSet = new SetVar(store, ident, new BoundSetDomain(new IntervalDomain(), rangeDomain));
        initAndRegisterSetVar(store, ident, varSet, node, initChild, table, outputVar);
        break;
      case 7: // bool set
        ident = ((ASTVarDeclItem) node).getIdent();
        varSet = new SetVar(store, ident, new BoundSetDomain(0, 1));
        initAndRegisterSetVar(store, ident, varSet, node, initChild, table, outputVar);
        break;
      case 8: // float
        ident = ((ASTVarDeclItem) node).getIdent();
        varFloat = new FloatVar(store, ident, MIN_FLOAT, MAX_FLOAT);
        table.addUnboundedFloatVar(varFloat);
        initAndRegisterFloatVar(store, ident, varFloat, node, initChild, table, outputVar);
        if (initChild >= node.jjtGetNumChildren()
            || !constant_float(node, initChild)
                && table.isCappedFloat(getScalarFlatExpr_varFloat(store, node, initChild))) {
          // its values are cut at the float range: no value, or those of such a variable
          table.addCappedFloat(varFloat);
        }
        break;
      case 9: // float interval
        ident = ((ASTVarDeclItem) node).getIdent();
        validateFloatInterval(ident, "float variable");
        double declaredValue = lowFloatInterval == highFloatInterval ? lowFloatInterval : 0;
        if (annotations.contains("is_defined_var") || annotations.contains("var_is_introduced")) {
          widenComputedFloatBounds();
        } else {
          widenDecimalFloatBounds();
        }
        varFloat = new FloatVar(store, ident, lowFloatInterval, highFloatInterval);
        poseNextToZeroValue(store, varFloat, declaredValue);
        initAndRegisterFloatVar(store, ident, varFloat, node, initChild, table, outputVar);
        break;
      default:
        throw new IllegalArgumentException("Not supported type in parameter; compilation aborted.");
    }
  }

  private void generateIntIntervalVariable(
      Store store, SimpleNode node, int initChild, Tables table, boolean outputVar) {
    String ident = ((ASTVarDeclItem) node).getIdent();
    if (lowInterval > highInterval) {
      throw Store.failException;
    }
    if (CHECK_BOUNDS && (lowInterval < IntDomain.MIN_INT || highInterval > IntDomain.MAX_INT)) {
      throw new ArithmeticException(
          "Bounds for " + ident + ": " + lowInterval + ".." + highInterval + " are too low/high");
    }
    IntVar varInt =
        INTERVAL
            ? new IntVar(store, ident, new IntervalDomain(lowInterval, highInterval))
            : new IntVar(store, ident, lowInterval, highInterval);
    initAndRegisterIntVar(store, ident, varInt, node, initChild, table, outputVar);
  }

  private void generateIntListVariable(
      Store store, SimpleNode node, int initChild, Tables table, boolean outputVar) {
    String ident = ((ASTVarDeclItem) node).getIdent();
    IntervalDomain dom = new IntervalDomain();
    for (Integer e : intList) {
      int element = e;
      if (CHECK_BOUNDS && (element < IntDomain.MIN_INT || element > IntDomain.MAX_INT)) {
        throw new ArithmeticException(
            "Domain value for " + ident + " is too high/low (" + element + ")");
      }
      dom.unionAdapt(element, element);
    }
    IntVar varInt = new IntVar(store, ident, denseIfSmall(dom));
    initAndRegisterIntVar(store, ident, varInt, node, initChild, table, outputVar);
  }

  /**
   * Returns a small dense domain with the values of the given domain when they span at most 64
   * values, as for variables declared with a range; otherwise the given domain.
   */
  private static IntDomain denseIfSmall(IntervalDomain dom) {
    if (INTERVAL || dom.isEmpty() || (long) dom.max() - dom.min() > 63L) {
      return dom;
    }
    int min = dom.min();
    long bits = 0;
    for (int i = 0; i < dom.size; i++) {
      for (int v = dom.leftElement(i), max = dom.rightElement(i); v <= max; v++) {
        bits |= 1L << (63 - (v - min));
      }
    }
    return new SmallDenseDomain(min, bits);
  }

  /**
   * Registers an integer variable in the table, optionally initializes it from the AST node, adds
   * it to search variables, and marks it as output if needed.
   */
  private void initAndRegisterIntVar(
      Store store,
      String ident,
      IntVar aVar,
      SimpleNode node,
      int initChild,
      Tables table,
      boolean outputVar) {
    table.addVariable(ident, aVar);
    if (initChild < node.jjtGetNumChildren()) {
      if (constant_int(node, initChild)) {
        int initVal = getScalarFlatExpr(node, initChild);
        noteInitialValue(initVal, initVal);
        aVar.domain.inValue(store.level, aVar, initVal);
      } else {
        IntVar initVar = getScalarFlatExpr_var(store, node, initChild);
        noteInitialValue(initVar);
        table.noteDeclaredEquality(aVar, initVar);
        pose(store, new XeqY(aVar, initVar));
      }
    }
    table.addSearchVar(aVar);
    if (outputVar) {
      table.addOutVar(aVar);
    }
  }

  /**
   * Registers a set variable in the table, optionally initializes it from the AST node, adds it to
   * search variables, and marks it as output if needed.
   */
  private void initAndRegisterSetVar(
      Store store,
      String ident,
      SetVar aVar,
      SimpleNode node,
      int initChild,
      Tables table,
      boolean outputVar) {
    table.addSetVariable(ident, aVar);
    if (initChild < node.jjtGetNumChildren()) {
      if (constant_set(node, initChild)) {
        IntDomain setValue = getSetLiteral(node, initChild);
        noteInitialValue(setValue);
        pose(store, new AeqS(aVar, setValue));
      } else {
        SetVar initSetVar = getSetFlatExpr_var(store, node, initChild);
        noteInitialValue(initSetVar);
        table.noteDeclaredEquality(aVar, initSetVar);
        pose(store, new AeqB(aVar, initSetVar));
      }
    }
    table.addSearchSetVar(aVar);
    if (outputVar) {
      table.addOutVar(aVar);
    }
    numberSetVariables++;
  }

  /**
   * Registers a float variable in the table, optionally initializes it from the AST node, adds it
   * to search variables, and marks it as output if needed.
   */
  private void initAndRegisterFloatVar(
      Store store,
      String ident,
      FloatVar aVar,
      SimpleNode node,
      int initChild,
      Tables table,
      boolean outputVar) {
    table.addFloatVariable(ident, aVar);
    if (initChild < node.jjtGetNumChildren()) {
      if (constant_float(node, initChild)) {
        double initValFloat = getScalarFlatExprFloat(node, initChild);
        noteInitialValue(initValFloat, initValFloat);
        if (!Double.isFinite(initValFloat) || isShortDecimal(initValFloat)) {
          aVar.domain.in(store.level, aVar, initValFloat, initValFloat);
        } else {
          // a value that is not its decimal (0.1) is the interval of the doubles next to it, which
          // holds the decimal (and prints as it)
          aVar.domain.in(store.level, aVar, Math.nextDown(initValFloat), Math.nextUp(initValFloat));
          if (Support.nextToZero(initValFloat)) {
            // the doubles next to +-4.9e-324 also hold zero, which is not the decimal
            pose(store, Support.decimalEquality(aVar, initValFloat));
          }
        }
      } else {
        FloatVar initVarFloat = getScalarFlatExpr_varFloat(store, node, initChild);
        noteInitialValue(initVarFloat.min(), initVarFloat.max());
        pose(store, new PeqQ(aVar, initVarFloat));
      }
    }
    if (aVar.min() == aVar.max()) {
      // fixed by its declaration, before any constraint: a constant of the model
      table.noteFloatFixedByDeclaration(aVar);
    }
    table.addSearchFloatVar(aVar);
    if (annotations.contains("is_defined_var") || annotations.contains("var_is_introduced")) {
      table.addIntroducedFloatVar(aVar);
    }
    if (outputVar) {
      table.addOutVar(aVar);
    }
    numberFloatVariables++;
  }

  private int computeArraySize(SimpleNode node) {
    return ((ASTVarDeclItem) node).getHighIndex() - ((ASTVarDeclItem) node).getLowIndex() + 1;
  }

  // FlatZinc declares each identifier once; a second declaration of x made a second variable that
  // was printed as x too, or replaced the first in the tables
  private static void declaredOnce(SimpleNode node, Tables table) {
    String ident = ((ASTVarDeclItem) node).getIdent();
    if (table.isIdentifier(ident)) {
      throw new IllegalArgumentException(
          "Symbol \"" + ident + "\" is declared more than once; execution aborted");
    }
  }

  void generateArray(SimpleNode node, Tables table, Store store) {
    declaredOnce(node, table);
    if (((ASTVarDeclItem) node).getKind() == 2) {
      generateArrayVariables(node, table, store);
    } else if (((ASTVarDeclItem) node).getKind() == 3) {
      generateArrayParameters(node, table);
    } else {
      throw new IllegalArgumentException("Internal error");
    }
  }

  void generateArrayParameters(SimpleNode node, Tables table) {

    initContext(table);

    int type = getType(node);

    int initChild = getAnnotations(node, 1);

    String ident = ((ASTVarDeclItem) node).getIdent();

    int size;
    int[] val;
    IntDomain[] setValue;
    switch (type) {
      case 0: // array of int
      case 1: // array of int interval
      case 2: // array of int list
      case 3: // array of bool
        size = computeArraySize(node);
        val = getArrayOfScalarFlatExpr(node, initChild, size);
        table.addIntArray(ident, val);
        break;
      case 4: // array of set int
      case 5: // array of set interval
      case 6: // array of set list
      case 7: // array of bool set
      case 10: // array of range set
        size = computeArraySize(node);
        setValue = getSetLiteralArray(node, initChild, size);
        table.addSetArray(ident, setValue);
        break;
      case 8: // array of float
      case 9:
        size = computeArraySize(node);
        double[] valFloat = getArrayOfScalarFlatExprFloat(node, initChild, size);
        table.addFloatArray(ident, valFloat);
        break;
      default:
        throw new IllegalArgumentException(
            "Not supported type in array parameter; compilation aborted.");
    }
  }

  void generateArrayVariables(SimpleNode node, Tables table, Store store) {

    initContext(table);
    indexBounds = new ArrayList<>();
    int type = getType(node);
    declaredType = type;
    int initChild = getArrayAnnotations(node, 1);
    String ident = ((ASTVarDeclItem) node).getIdent();
    noteClampedDomain(ident);
    if (initChild < node.jjtGetNumChildren() && (type == 1 || type == 2 || type == 5)) {
      // the declared element domain is imposed on the elements of the value as declared
      dictionary.noteExactClampedArray(ident);
    }
    noteNarrowedSetDomain(type);
    boolean outputArray = annotations.contains(OUTPUT_ARRAY);
    OutputArrayAnnotation outArrayAnn =
        outputArray ? new OutputArrayAnnotation(ident, indexBounds) : null;

    switch (type) {
      case 0:
        generateArrayVariablesInt(node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 1:
        generateArrayVariablesIntInterval(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 2:
        generateArrayVariablesIntList(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 3:
        generateArrayVariablesBool(node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 4:
        generateArrayVariablesSetInt(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 5:
        generateArrayVariablesSetInterval(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 6:
        generateArrayVariablesSetList(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 7:
        generateArrayVariablesBoolSet(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 10:
        generateArrayVariablesRangeSet(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 8:
        generateArrayVariablesFloat(node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      case 9:
        generateArrayVariablesFloatInterval(
            node, table, store, ident, initChild, outputArray, outArrayAnn);
        break;
      default:
        throw new IllegalArgumentException(
            "Not supported type in array parameter; compilation aborted.");
    }
    checkArrayVariablesSize(node, table, ident, outputArray);
  }

  // the value of an array of variables has the length of its declaration, and output_array the
  // same number of elements: a model that differs was solved and printed with the value's length
  private void checkArrayVariablesSize(
      SimpleNode node, Tables table, String ident, boolean outputArray) {
    int size = computeArraySize(node);
    Object[] value = table.variableArrayTable.get(ident);
    if (value == null) {
      value = table.variableFloatArrayTable.get(ident);
    }
    if (value == null) {
      value = table.setVariableArrayTable.get(ident);
    }
    if (value != null && value.length != size) {
      throw new IllegalArgumentException(
          "Different size declaration and initialization of variable array "
              + ident
              + "; compilation aborted.");
    }
    if (outputArray) {
      long cells = 1;
      for (IntDomain d : indexBounds) {
        cells *= d.getSize();
      }
      if (cells != size) {
        throw new IllegalArgumentException(
            "Index sets of "
                + OUTPUT_ARRAY
                + " of "
                + ident
                + " do not have its "
                + size
                + " elements; execution aborted");
      }
    }
  }

  private void generateArrayVariablesInt(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    IntVar[] varArrayInt;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayInt = getScalarFlatExpr_ArrayVar(store, node, initChild);
    } else {
      varArrayInt = createIntVarArray(store, ident, size, MIN_INT, MAX_INT, table);
      // unbounded declarations are narrowed to JaCoP's range too
      dictionary.noteUnboundedDomain(ident);
    }
    registerIntArray(table, ident, varArrayInt, outputArray, outArrayAnn);
  }

  private IntVar[] createIntVarArray(
      Store store, String ident, int size, int low, int high, Tables table) {
    IntVar[] a = new IntVar[size];
    for (int i = 0; i < size; i++) {
      a[i] = new IntVar(store, ident + "[" + i + "]", low, high);
    }
    table.addSearchArray(a);
    return a;
  }

  private void generateArrayVariablesIntInterval(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    // an array without elements constrains nothing, whatever its element domain
    if (lowInterval > highInterval && size > 0) {
      throw Store.failException;
    }
    IntVar[] varArrayInt;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayInt = getScalarFlatExpr_ArrayVar(store, node, initChild);
      // the declared element domain holds every element of the value
      for (IntVar e : varArrayInt) {
        e.domain.in(store.level, e, declaredBound(false), declaredBound(true));
      }
    } else {
      varArrayInt = new IntVar[size];
      for (int i = 0; i < size; i++) {
        varArrayInt[i] =
            INTERVAL
                ? new IntVar(
                    store, ident + "[" + i + "]", new IntervalDomain(lowInterval, highInterval))
                : new IntVar(store, ident + "[" + i + "]", lowInterval, highInterval);
      }
      table.addSearchArray(varArrayInt);
    }
    registerIntArray(table, ident, varArrayInt, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesIntList(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    IntVar[] varArrayInt;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayInt = getScalarFlatExpr_ArrayVar(store, node, initChild);
      IntervalDomain dom = new IntervalDomain();
      for (Integer e : declaredIntList != null ? declaredIntList : intList) {
        dom.unionAdapt(e, e);
      }
      for (IntVar e : varArrayInt) {
        e.domain.in(store.level, e, dom);
      }
    } else {
      varArrayInt = new IntVar[size];
      for (int i = 0; i < size; i++) {
        IntervalDomain dom = new IntervalDomain();
        for (Integer e : intList) {
          dom.unionAdapt(e, e);
        }
        varArrayInt[i] = new IntVar(store, ident + "[" + i + "]", denseIfSmall(dom));
      }
      table.addSearchArray(varArrayInt);
    }
    registerIntArray(table, ident, varArrayInt, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesBool(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    IntVar[] varArrayInt;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayInt = getScalarFlatExpr_ArrayVar(store, node, initChild);
      for (int i = 0; i < varArrayInt.length; i++) {
        // a bool parameter (an identifier or an element of a parameter array) is read as the
        // integer constant 0 or 1, which output_array printed as a number
        if (!(varArrayInt[i] instanceof BooleanVar) && varArrayInt[i].singleton()) {
          varArrayInt[i] = dictionary.getConstantBoolean(varArrayInt[i].value());
        }
      }
    } else {
      varArrayInt = new IntVar[size];
      for (int i = 0; i < size; i++) {
        varArrayInt[i] = new BooleanVar(store, ident + "[" + i + "]");
      }
      table.addSearchArray(varArrayInt);
      numberBooleanVariables += size;
    }
    registerIntArray(table, ident, varArrayInt, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesSetInt(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    SetVar[] varArraySet;
    if (initChild < node.jjtGetNumChildren()) {
      varArraySet = getSetFlatExpr_ArrayVar(store, node, initChild);
    } else {
      varArraySet = new SetVar[size];
      for (int i = 0; i < size; i++) {
        varArraySet[i] =
            new SetVar(store, ident + "[" + i + "]", new BoundSetDomain(MIN_INT, MAX_INT));
      }
      // the elements beyond JaCoP's range are cut off, as for var int
      dictionary.noteUnboundedDomain(ident);
      dictionary.noteNarrowedSetDomain();
      table.addSearchSetArray(varArraySet);
      numberSetVariables += size;
    }
    registerSetArray(table, ident, varArraySet, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesSetInterval(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    SetVar[] varArraySet;
    if (initChild < node.jjtGetNumChildren()) {
      varArraySet = getSetFlatExpr_ArrayVar(store, node, initChild);
      inLub(
          store,
          varArraySet,
          lowInterval > highInterval
              ? new IntervalDomain()
              : new IntervalDomain(declaredBound(false), declaredBound(true)));
    } else {
      varArraySet = new SetVar[size];
      for (int i = 0; i < size; i++) {
        varArraySet[i] =
            lowInterval > highInterval
                ? new SetVar(store, ident + "[" + i + "]", new BoundSetDomain())
                : new SetVar(
                    store,
                    ident + "[" + i + "]",
                    new BoundSetDomain(
                        new IntervalDomain(), new IntervalDomain(lowInterval, highInterval)));
      }
      table.addSearchSetArray(varArraySet);
      numberSetVariables += size;
    }
    registerSetArray(table, ident, varArraySet, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesSetList(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    SetVar[] varArraySet;
    if (initChild < node.jjtGetNumChildren()) {
      varArraySet = getSetFlatExpr_ArrayVar(store, node, initChild);
      IntDomain sd = new IntervalDomain();
      for (Integer e : intList) {
        sd.unionAdapt(e, e);
      }
      inLub(store, varArraySet, sd);
    } else {
      varArraySet = new SetVar[size];
      for (int i = 0; i < size; i++) {
        IntDomain sd = new IntervalDomain();
        for (Integer e : intList) {
          sd.unionAdapt(e, e);
        }
        varArraySet[i] =
            new SetVar(store, ident + "[" + i + "]", new BoundSetDomain(new IntervalDomain(), sd));
      }
      table.addSearchSetArray(varArraySet);
      numberSetVariables += size;
    }
    registerSetArray(table, ident, varArraySet, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesBoolSet(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    SetVar[] varArraySet;
    if (initChild < node.jjtGetNumChildren()) {
      varArraySet = getSetFlatExpr_ArrayVar(store, node, initChild);
      inLub(store, varArraySet, new IntervalDomain(0, 1));
    } else {
      varArraySet = new SetVar[size];
      for (int i = 0; i < size; i++) {
        varArraySet[i] = new SetVar(store, ident + "[" + i + "]", new BoundSetDomain(0, 1));
      }
      table.addSearchSetArray(varArraySet);
      numberSetVariables += size;
    }
    registerSetArray(table, ident, varArraySet, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesRangeSet(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    SetVar[] varArraySet;
    if (initChild < node.jjtGetNumChildren()) {
      varArraySet = getSetFlatExpr_ArrayVar(store, node, initChild);
      inLub(store, varArraySet, rangeDomain);
    } else {
      varArraySet = new SetVar[size];
      for (int i = 0; i < size; i++) {
        varArraySet[i] =
            new SetVar(
                store,
                ident + "[" + i + "]",
                new BoundSetDomain(new IntervalDomain(), rangeDomain));
      }
      table.addSearchSetArray(varArraySet);
      numberSetVariables += size;
    }
    registerSetArray(table, ident, varArraySet, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesFloat(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    int size = computeArraySize(node);
    FloatVar[] varArrayFloat;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayFloat = getScalarFlatExpr_ArrayVarFloat(store, node, initChild);
    } else {
      varArrayFloat = new FloatVar[size];
      for (int i = 0; i < size; i++) {
        varArrayFloat[i] = new FloatVar(store, ident + "[" + i + "]", MIN_FLOAT, MAX_FLOAT);
        table.addUnboundedFloatVar(varArrayFloat[i]);
        table.addCappedFloat(varArrayFloat[i]);
      }
      table.addSearchFloatArray(varArrayFloat);
      numberFloatVariables += size;
    }
    registerFloatArray(table, ident, varArrayFloat, outputArray, outArrayAnn);
  }

  private void generateArrayVariablesFloatInterval(
      SimpleNode node,
      Tables table,
      Store store,
      String ident,
      int initChild,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    // the declared bounds hold a constant element beyond JaCoP's float range that lies within them
    double declaredLow = lowFloatInterval;
    double declaredHigh = highFloatInterval;
    double declaredValue = declaredLow == declaredHigh ? declaredLow : 0;
    int size = computeArraySize(node);
    // an array without elements constrains nothing, whatever its element domain
    if (size > 0) {
      validateFloatInterval(ident, "array float variable");
      widenDecimalFloatBounds();
    }
    FloatVar[] varArrayFloat;
    if (initChild < node.jjtGetNumChildren()) {
      varArrayFloat = getScalarFlatExpr_ArrayVarFloat(store, node, initChild);
      double low = declaredLow < MIN_FLOAT ? declaredLow : lowFloatInterval;
      double high = declaredHigh > MAX_FLOAT ? declaredHigh : highFloatInterval;
      for (FloatVar e : varArrayFloat) {
        e.domain.in(store.level, e, low, high);
        poseNextToZeroValue(store, e, declaredValue);
      }
    } else {
      varArrayFloat = new FloatVar[size];
      for (int i = 0; i < size; i++) {
        varArrayFloat[i] =
            new FloatVar(store, ident + "[" + i + "]", lowFloatInterval, highFloatInterval);
        poseNextToZeroValue(store, varArrayFloat[i], declaredValue);
      }
      table.addSearchFloatArray(varArrayFloat);
      numberFloatVariables += size;
    }
    registerFloatArray(table, ident, varArrayFloat, outputArray, outArrayAnn);
  }

  // the declared element domain holds every element of the value of an array of set variables
  private static void inLub(Store store, SetVar[] value, IntDomain lub) {
    for (SetVar e : value) {
      e.domain.inLub(store.level, e, lub);
    }
  }

  private void registerIntArray(
      Tables table,
      String ident,
      IntVar[] array,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    table.addVariableArray(ident, array);
    // the output keeps its own copy: Tables.getVariableArray writes the aliases into the stored
    // array, and an integer of bool2int would then print as its Boolean
    registerOutputArray(table, outputArray, outArrayAnn, array.clone());
  }

  private void registerSetArray(
      Tables table,
      String ident,
      SetVar[] array,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    table.addSetVariableArray(ident, array);
    registerOutputArray(table, outputArray, outArrayAnn, array);
  }

  private void registerFloatArray(
      Tables table,
      String ident,
      FloatVar[] array,
      boolean outputArray,
      OutputArrayAnnotation outArrayAnn) {
    table.addVariableFloatArray(ident, array);
    registerOutputArray(table, outputArray, outArrayAnn, array);
  }

  private void registerOutputArray(
      Tables table, boolean outputArray, OutputArrayAnnotation outArrayAnn, Var[] array) {
    if (outputArray) {
      outArrayAnn.setArray(array);
      table.addOutArray(outArrayAnn);
    }
  }

  // 0 - int; 1 - int interval; 2 - int list; 3 - bool;
  // 4 - set int; 5 - set interval; 6 - set list; 7- bool set;
  // 8 - float; 9 - float interval;
  // 10- range set {|1..n, m, ...|}
  int getType(SimpleNode node) {
    clampedInterval = null;
    clampedList = null;
    declaredIntList = null;
    SimpleNode child = (SimpleNode) node.jjtGetChild(0);
    if (child.getId() == JJTINTTIEXPRTAIL) {
      return getTypeFromIntTail((ASTIntTiExprTail) child);
    }
    if (child.getId() == JJTBOOLTIEXPRTAIL) {
      return 3;
    }
    if (child.getId() == JJTSETTIEXPRTAIL) {
      return getTypeFromSetTail(child);
    }
    if (child.getId() == JJTFLOATTIEXPRTAIL) {
      return getTypeFromFloatTail((ASTFloatTiExprTail) child);
    }
    return -1;
  }

  private int getTypeFromIntTail(ASTIntTiExprTail child) {
    int intType = child.getType();
    switch (intType) {
      case 0:
        break;
      case 1:
        extractIntInterval(child);
        break;
      case 2:
        extractIntList((ASTIntLiterals) child.jjtGetChild(0));
        narrowIntList();
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
    return intType;
  }

  private int getTypeFromSetTail(SimpleNode child) {
    SimpleNode grandChild = (SimpleNode) child.jjtGetChild(0);
    if (grandChild.getId() == JJTINTTIEXPRTAIL) {
      return getSetTypeFromIntTail(grandChild);
    }
    if (grandChild.getId() == JJTBOOLTIEXPRTAIL) {
      return 7;
    }
    return -1;
  }

  private int getSetTypeFromIntTail(SimpleNode grandChild) {
    int intType = ((ASTIntTiExprTail) grandChild).getType();
    switch (intType) {
      case 0:
        break;
      case 1:
        extractIntInterval((ASTIntTiExprTail) grandChild);
        break;
      case 2:
        extractIntList((ASTIntLiterals) grandChild.jjtGetChild(0));
        break;
      case 3: // range set
        rangeDomain = new IntervalDomain();
        int n = grandChild.jjtGetNumChildren();
        for (int i = 0; i < n; i++) {
          SimpleNode setElement = (SimpleNode) grandChild.jjtGetChild(i);
          if (setElement.getId() == JJTSETELEMENT) {
            SimpleNode e1 = (SimpleNode) setElement.jjtGetChild(0);
            if (e1.getId() == JJTSCALARFLATEXPR) {
              rangeDomain.unionAdapt(((ASTScalarFlatExpr) e1).getInt());
            } else if (e1.getId() == JJTINTFLATEXPR) {
              SimpleNode e2 = (SimpleNode) setElement.jjtGetChild(1);
              rangeDomain.unionAdapt(
                  new Interval(((ASTIntFlatExpr) e1).getInt(), ((ASTIntFlatExpr) e2).getInt()));
            }
          }
        }
        return 10;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
    return intType + 4;
  }

  private int getTypeFromFloatTail(ASTFloatTiExprTail child) {
    int doubleType = child.getType();
    switch (doubleType) {
      case 0:
        break;
      case 1:
        lowFloatInterval = child.getLow();
        highFloatInterval = child.getHigh();
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
    return doubleType + 8;
  }

  /**
   * Helper method to process annotation nodes.
   *
   * @param child the annotation node
   * @return true if annotation was processed, false otherwise
   */
  private boolean processAnnotation(SimpleNode child) {
    SimpleNode grandchild = (SimpleNode) child.jjtGetChild(0);
    if (grandchild.getId() == JJTANNEXPR) {
      annotations.add(parseAnnExpr(grandchild, 0));
      return true;
    }
    return false;
  }

  int getAnnotations(SimpleNode node, int i) {
    int j = i;
    int count = node.jjtGetNumChildren();
    if (j < count) {
      SimpleNode child = (SimpleNode) node.jjtGetChild(j);
      while (j < count && child.getId() == JJTANNOTATION) {
        processAnnotation(child);

        j++;
        if (j < count) {
          child = (SimpleNode) node.jjtGetChild(j);
        }
      }
    }

    return j;
  }

  String parseAnnExpr(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      // string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) {
        case 2 -> // ident
            ((ASTScalarFlatExpr) child).getIdent();
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in annotation; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException("Not supported annotation type; compilation aborted.");
    }
  }

  int getArrayAnnotations(SimpleNode node, int i) {

    int j = i;
    int count = node.jjtGetNumChildren();

    if (j < count) {
      SimpleNode child = (SimpleNode) node.jjtGetChild(j);
      while (j < count && child.getId() == JJTANNOTATION) {
        String id = ((ASTAnnotation) child).getAnnId();

        if (OUTPUT_ARRAY.equals(id)) {
          processOutputArrayAnnotation(child);
        } else {
          annotations.add(parseAnnExpr((SimpleNode) child.jjtGetChild(0), 0));
        }
        j++;
        if (j < count) {
          child = (SimpleNode) node.jjtGetChild(j);
        }
      }
    }

    return j;
  }

  private void processOutputArrayAnnotation(SimpleNode child) {
    annotations.add(OUTPUT_ARRAY);
    child = (SimpleNode) child.jjtGetChild(0);
    int noAnnotations = child.jjtGetNumChildren();
    for (int nc = 0; nc < noAnnotations; nc++) {
      SimpleNode nchild = (SimpleNode) child.jjtGetChild(nc);
      int no = nchild.jjtGetNumChildren();
      if (no > 1 || ((SimpleNode) nchild.jjtGetChild(0)).getId() != JJTANNEXPR) {
        throw new IllegalArgumentException(
            "More than one annotation expression in "
                + OUTPUT_ARRAY
                + " annotation; execution aborted");
      }
      addIndexBoundsFromAnnotation((SimpleNode) nchild.jjtGetChild(0));
    }
  }

  private void addIndexBoundsFromAnnotation(SimpleNode grandchild) {
    int number = grandchild.jjtGetNumChildren();
    if (number != 1) {
      return;
    }
    SimpleNode setLiteral = (SimpleNode) grandchild.jjtGetChild(0);
    if (setLiteral.getId() != JJTSETLITERAL) {
      throw new IllegalArgumentException(
          "Wrong expression in " + OUTPUT_ARRAY + " annotation; execution aborted");
    }
    if (((ASTSetLiteral) setLiteral).getType() == 0) {
      indexBounds.add(parseSetLiteralInterval(setLiteral));
    } else if (((ASTSetLiteral) setLiteral).getType() == 1) {
      indexBounds.add(parseSetLiteralList(setLiteral));
    } else {
      throw new IllegalArgumentException(
          "Unexpected set literal in " + OUTPUT_ARRAY + " annotation; execution aborted");
    }
  }

  private IntDomain parseSetLiteralInterval(SimpleNode setLiteral) {
    int sn = setLiteral.jjtGetNumChildren();
    if (sn != 2) {
      throw new IllegalArgumentException(
          "Unexpected set literal in " + OUTPUT_ARRAY + " annotation; execution aborted");
    }
    int low = ((ASTIntFlatExpr) setLiteral.jjtGetChild(0)).getInt();
    int high = ((ASTIntFlatExpr) setLiteral.jjtGetChild(1)).getInt();
    // 1..0 is the index set of an empty array, which IntervalDomain(1, 0) refuses under asserts
    return low > high ? new IntervalDomain() : new IntervalDomain(low, high);
  }

  private IntDomain parseSetLiteralList(SimpleNode setLiteral) {
    int sn = setLiteral.jjtGetNumChildren();
    IntDomain indexes = new IntervalDomain();
    for (int k = 0; k < sn; k++) {
      int el = ((ASTScalarFlatExpr) setLiteral.jjtGetChild(k)).getInt();
      indexes.unionAdapt(el);
    }
    return indexes;
  }

  boolean constant_int(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      // string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) { // int
        case 0, 1 -> // bool
            true;
        case 2 -> {
          Integer n = dictionary.checkInt(((ASTScalarFlatExpr) child).getIdent());
          yield n != null;
        }
        case 3 -> {
          int[] an = dictionary.getIntArray(((ASTScalarFlatExpr) child).getIdent());
          yield an != null;
        }
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  boolean constant_float(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);

    if (child.getId() == JJTSCALARFLATEXPR) {
      // string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) {
        case 2 -> {
          Double n = dictionary.checkFloat(((ASTScalarFlatExpr) child).getIdent());
          yield n != null;
        }
        case 3 -> {
          double[] an = dictionary.getFloatArray(((ASTScalarFlatExpr) child).getIdent());
          yield an != null;
        }
        case 5 -> // float
            true;
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  boolean constant_set(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSETLITERAL) { // SCALARFLATEXPR) {
      // string & float;
      return switch (((ASTSetLiteral) child).getType()) { // interval
        // list
        case 0, 1, 2 -> // range set
            true;
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else if (child.getId() == JJTSCALARFLATEXPR) {
      // int, bool, string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) {
        case 2 -> {
          IntDomain n = dictionary.getSet(((ASTScalarFlatExpr) child).getIdent());
          yield n != null;
        }
        case 3 -> {
          IntDomain[] an = dictionary.getSetArray(((ASTScalarFlatExpr) child).getIdent());
          yield an != null;
        }
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  int getScalarFlatExpr(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      // string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) {
        case 0 -> // int
            ((ASTScalarFlatExpr) child).getInt();
        case 1 -> // bool
            ((ASTScalarFlatExpr) child).getInt();
        case 2 -> // ident
            dictionary.getInt(((ASTScalarFlatExpr) child).getIdent());
        case 3 -> { // array acces
          ASTScalarFlatExpr e = (ASTScalarFlatExpr) child;
          int[] array = dictionary.getIntArray(e.getIdent());
          checkElement(e, array == null ? -1 : array.length);
          yield array[e.getInt()];
        }
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  double getScalarFlatExprFloat(SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);

    if (child.getId() == JJTSCALARFLATEXPR) {
      // string & float;
      return switch (((ASTScalarFlatExpr) child).getType()) {
        case 5 -> // float
            ((ASTScalarFlatExpr) child).getFloat();
        // a float parameter, which constant_float accepts too
        case 2 -> // ident
            dictionary.getFloat(((ASTScalarFlatExpr) child).getIdent());
        case 3 -> { // array acces
          ASTScalarFlatExpr e = (ASTScalarFlatExpr) child;
          double[] array = dictionary.getFloatArray(e.getIdent());
          checkElement(e, array == null ? -1 : array.length);
          yield array[e.getInt()];
        }
        default ->
            throw new IllegalArgumentException(
                "Not supported scalar in parameter; compilation aborted.");
      };
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  IntVar[] getScalarFlatExpr_ArrayVar(Store store, SimpleNode node, int index) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    if (child.getId() == JJTARRAYLITERAL) {
      int count = child.jjtGetNumChildren();
      IntVar[] av = new IntVar[count];
      for (int i = 0; i < count; i++) {
        av[i] = getScalarFlatExpr_var(store, child, i);
      }
      return av;
    } else {
      throw new IllegalArgumentException(
          "Expeceted array literal, found " + child.getId() + " ; compilation aborted.");
    }
  }

  FloatVar[] getScalarFlatExpr_ArrayVarFloat(Store store, SimpleNode node, int index) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    if (child.getId() == JJTARRAYLITERAL) {
      int count = child.jjtGetNumChildren();
      FloatVar[] av = new FloatVar[count];
      for (int i = 0; i < count; i++) {
        av[i] = getScalarFlatExpr_varFloat(store, child, i);
      }
      return av;
    } else {
      throw new IllegalArgumentException(
          "Expeceted array literal, found " + child.getId() + " ; compilation aborted.");
    }
  }

  IntVar getScalarFlatExpr_var(Store store, SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      switch (((ASTScalarFlatExpr) child).getType()) {
        case 0: // int
          int val = ((ASTScalarFlatExpr) child).getInt();
          return dictionary.getConstant(val); // new IntVar(store, val, val);
        case 1: // bool
          val = ((ASTScalarFlatExpr) child).getInt();
          return dictionary.getConstantBoolean(val);
        case 2: // ident
          IntVar v = dictionary.getVariable(((ASTScalarFlatExpr) child).getIdent());
          if (v != null) {
            return v;
          } else {
            Integer n = dictionary.getInt(((ASTScalarFlatExpr) child).getIdent());
            return dictionary.getConstant(n);
          }
        case 3: // array acces
          ASTScalarFlatExpr e = (ASTScalarFlatExpr) child;
          IntVar[] array = dictionary.getVariableArray(e.getIdent());
          checkElement(e, array == null ? -1 : array.length);
          IntVar avar = array[e.getInt()];
          if (avar != null) {
            return avar;
          } else {
            Integer an = dictionary.getIntArray(e.getIdent())[e.getInt()];
            return dictionary.getConstant(an);
          }
        default: // string & float;
          throw new IllegalArgumentException(
              "Not supported scalar in parameter; compilation aborted.");
      }
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  // an initial value a[i] names an array of the given length (-1 for no array) and an index in it,
  // reported as the arguments of a constraint are
  private static void checkElement(ASTScalarFlatExpr e, int length) {
    if (length < 0) {
      throw new IllegalArgumentException(
          "Symbol \""
              + e.getIdent()
              + "\" does not have assigned value when refered; execution aborted");
    }
    if (e.getInt() < 0 || e.getInt() >= length) {
      throw new IllegalArgumentException(
          "Index out of bound for " + e.getIdent() + "[" + (e.getInt() + 1) + "]");
    }
  }

  FloatVar getScalarFlatExpr_varFloat(Store store, SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      switch (((ASTScalarFlatExpr) child).getType()) {
        case 2: // ident
          FloatVar v = dictionary.getFloatVariable(((ASTScalarFlatExpr) child).getIdent());
          if (v != null) {
            return v;
          } else {
            Double n = dictionary.getFloat(((ASTScalarFlatExpr) child).getIdent());
            return dictionary.getFloatConstant(n);
          }
        case 3: // array acces
          ASTScalarFlatExpr e = (ASTScalarFlatExpr) child;
          FloatVar[] array = dictionary.getVariableFloatArray(e.getIdent());
          checkElement(e, array == null ? -1 : array.length);
          FloatVar avar = array[e.getInt()];
          if (avar != null) {
            return avar;
          } else {
            Double an = dictionary.getFloatArray(e.getIdent())[e.getInt()];
            return dictionary.getFloatConstant(an);
          }
        case 5: // float
          return dictionary.getFloatConstant(((ASTScalarFlatExpr) child).getFloat());
        default: // string & float;
          throw new IllegalArgumentException(
              "Not supported scalar in parameter; compilation aborted.");
      }
    } else {
      throw new IllegalArgumentException(
          "Not supported parameter assignment; compilation aborted.");
    }
  }

  SetVar[] getSetFlatExpr_ArrayVar(Store store, SimpleNode node, int index) {

    SimpleNode child = (SimpleNode) node.jjtGetChild(index);

    if (child.getId() == JJTARRAYLITERAL) {
      int count = child.jjtGetNumChildren();
      SetVar[] av = new SetVar[count];
      for (int i = 0; i < count; i++) {
        av[i] = getSetFlatExpr_var(store, child, i);
      }
      return av;
    } else {
      throw new IllegalArgumentException(
          "Expeceted array literal, found " + child.getId() + " ; compilation aborted.");
    }
  }

  SetVar getSetFlatExpr_var(Store store, SimpleNode node, int i) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(i);
    if (child.getId() == JJTSCALARFLATEXPR) {
      return getSetVarFromScalarFlatExpr(store, (ASTScalarFlatExpr) child);
    }
    if (child.getId() == JJTSETLITERAL) {
      IntDomain s = getSetLiteral(node, i);
      return new SetVar(store, new BoundSetDomain(s, s));
    }
    throw new IllegalArgumentException(
        "Not supported parameter assignment "
            + ((ASTScalarFlatExpr) child).getIdent()
            + "; compilation aborted.");
  }

  private SetVar getSetVarFromScalarFlatExpr(Store store, ASTScalarFlatExpr child) {
    switch (child.getType()) {
      case 2: // ident
        SetVar v = dictionary.getSetVariable(child.getIdent());
        if (v != null) {
          return v;
        }
        IntDomain n = dictionary.getSet(child.getIdent());
        if (n != null) {
          return new SetVar(store, new BoundSetDomain(n, n));
        }
        break;
      case 3: // array access
        SetVar[] array = dictionary.getSetVariableArray(child.getIdent());
        checkElement(child, array == null ? -1 : array.length);
        SetVar avar = array[child.getInt()];
        if (avar != null) {
          return avar;
        }
        IntDomain an = dictionary.getSetArray(child.getIdent())[child.getInt()];
        if (an != null) {
          return new SetVar(store, new BoundSetDomain(an, an));
        }
        break;
      default:
        throw new IllegalArgumentException(
            "Not supported scalar in parameter " + child.getIdent() + "; compilation aborted.");
    }
    throw new IllegalArgumentException(
        "Not supported parameter assignment " + child.getIdent() + "; compilation aborted.");
  }

  int[] getArrayOfScalarFlatExpr(SimpleNode node, int index, int size) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    int count = child.jjtGetNumChildren();
    int[] packed = child.packedInts();
    if (packed != null && count == size) {
      // the declaration is dropped once read, and nothing changes a parameter array
      return packed;
    }
    if (count == size) {
      int[] aa = new int[size];
      for (int i = 0; i < count; i++) {
        aa[i] = getScalarFlatExpr(child, i);
      }
      return aa;
    } else {
      throw new IllegalArgumentException(
          "Different size declaration and initialization of int array; compilation aborted.");
    }
  }

  double[] getArrayOfScalarFlatExprFloat(SimpleNode node, int index, int size) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    int count = child.jjtGetNumChildren();
    if (count == size) {
      double[] aa = new double[size];
      for (int i = 0; i < count; i++) {
        aa[i] = getScalarFlatExprFloat(child, i);
      }
      return aa;
    } else {
      throw new IllegalArgumentException(
          "Different size declaration and initialization of float array; compilation aborted.");
    }
  }

  IntDomain getSetLiteral(SimpleNode node, int index) {
    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    if (child.getId() == JJTSETLITERAL) {
      return getSetLiteralFromSetLiteralNode((ASTSetLiteral) child);
    }
    if (child.getId() == JJTSCALARFLATEXPR) {
      return getSetLiteralFromScalarExpr((ASTScalarFlatExpr) child);
    }
    return new IntervalDomain();
  }

  private IntDomain getSetLiteralFromSetLiteralNode(ASTSetLiteral child) {
    return switch (child.getType()) {
      case 0 -> getSetLiteralInterval(child);
      case 1 -> getSetLiteralList(child);
      case 2 -> getSetLiteralRange(child);
      default -> throw new IllegalArgumentException("Set type not supported; compilation aborted.");
    };
  }

  private IntDomain getSetLiteralInterval(ASTSetLiteral child) {
    SimpleNode grandChild1 = (SimpleNode) child.jjtGetChild(0);
    SimpleNode grandChild2 = (SimpleNode) child.jjtGetChild(1);
    if (grandChild1.getId() == JJTINTFLATEXPR && grandChild2.getId() == JJTINTFLATEXPR) {
      int i1 = ((ASTIntFlatExpr) grandChild1).getInt();
      int i2 = ((ASTIntFlatExpr) grandChild2).getInt();
      return i1 > i2 ? new IntervalDomain() : new IntervalDomain(i1, i2);
    }
    return new IntervalDomain();
  }

  private IntDomain getSetLiteralList(ASTSetLiteral child) {
    IntDomain s = new IntervalDomain();
    int count = child.jjtGetNumChildren();
    for (int i = 0; i < count; i++) {
      s.unionAdapt(getScalarFlatExpr(child, i));
    }
    return s;
  }

  private IntDomain getSetLiteralRange(ASTSetLiteral child) {
    IntDomain d = new IntervalDomain();
    int n = child.jjtGetNumChildren();
    for (int i = 0; i < n; i++) {
      SimpleNode setElement = (SimpleNode) child.jjtGetChild(i);
      if (setElement.getId() == JJTSETELEMENT) {
        appendSetElementToDomain(d, setElement);
      }
    }
    return d;
  }

  private void appendSetElementToDomain(IntDomain d, SimpleNode setElement) {
    SimpleNode e1 = (SimpleNode) setElement.jjtGetChild(0);
    if (e1.getId() == JJTSCALARFLATEXPR) {
      d.unionAdapt(((ASTScalarFlatExpr) e1).getInt());
    } else if (e1.getId() == JJTINTFLATEXPR) {
      SimpleNode e2 = (SimpleNode) setElement.jjtGetChild(1);
      d.unionAdapt(new Interval(((ASTIntFlatExpr) e1).getInt(), ((ASTIntFlatExpr) e2).getInt()));
    }
  }

  private IntDomain getSetLiteralFromScalarExpr(ASTScalarFlatExpr child) {
    return switch (child.getType()) {
      case 0, 1 ->
          throw new IllegalArgumentException("Set initialization fault; compilation aborted.");
      case 2 -> dictionary.getSet(child.getIdent());
      case 3 -> {
        IntDomain[] array = dictionary.getSetArray(child.getIdent());
        checkElement(child, array == null ? -1 : array.length);
        yield array[child.getInt()];
      }
      case 4, 5 ->
          throw new IllegalArgumentException("Set initialization fault; compilation aborted.");
      default ->
          throw new IllegalArgumentException("Set initialization fault; compilation aborted.");
    };
  }

  // Arrays of set parameters at least this long keep each distinct set once.
  private static final int SHARED_SETS_LENGTH = 1024;

  // The distinct sets of long set parameter arrays, by their intervals.
  private final Map<SetKey, IntDomain> sharedSets = new HashMap<>();

  /** A set of integers compared by its intervals. */
  private record SetKey(int[] bounds) {
    static SetKey of(IntDomain d) {
      if (!(d instanceof IntervalDomain id)) {
        return null;
      }
      int[] bounds = new int[2 * id.noIntervals()];
      for (int i = 0; i < id.noIntervals(); i++) {
        bounds[2 * i] = id.getInterval(i).min();
        bounds[2 * i + 1] = id.getInterval(i).max();
      }
      return new SetKey(bounds);
    }

    @Override
    public boolean equals(Object o) {
      return o instanceof SetKey(int[] other) && Arrays.equals(bounds, other);
    }

    @Override
    public int hashCode() {
      return Arrays.hashCode(bounds);
    }

    @Override
    public String toString() {
      return "SetKey" + Arrays.toString(bounds);
    }
  }

  IntDomain[] getSetLiteralArray(SimpleNode node, int index, int size) {
    IntDomain[] s = new IntDomain[size];
    int arrayIndex = 0;
    // the labels of an MDD repeat a few sets millions of times: 31 million sets, 4.2 GB, while
    // MagicSquare-mdd-16 (XCSP 2023) was read; parameters are never changed, so they are shared
    boolean shared = size >= SHARED_SETS_LENGTH;

    SimpleNode child = (SimpleNode) node.jjtGetChild(index);
    if (child.getId() == JJTARRAYLITERAL) {
      int count = child.jjtGetNumChildren();
      if (count == size) {
        for (int i = 0; i < count; i++) {
          IntDomain d = getSetLiteral(child, i);
          SetKey key = shared ? SetKey.of(d) : null;
          s[arrayIndex++] = key == null ? d : sharedSets.computeIfAbsent(key, k -> d);
        }
      } else {
        throw new IllegalArgumentException(
            "Different array sizes in specification and initialization; compilation aborted.");
      }
    }
    return s;
  }

  void pose(Store store, Constraint c) throws FailException {

    store.imposeWithConsistency(c);

    if (options.debug()) {
      FzConsole.println("% " + c);
    }
  }
}
