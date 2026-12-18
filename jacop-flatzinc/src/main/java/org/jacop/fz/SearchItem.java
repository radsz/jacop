/*
 * SearchItem.java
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.stream.IntStream;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatVar;
import org.jacop.floats.search.FloatImpacts;
import org.jacop.floats.search.LargestDomainFloat;
import org.jacop.floats.search.LargestMaxFloat;
import org.jacop.floats.search.MaxRegretFloat;
import org.jacop.floats.search.SmallestDomainFloat;
import org.jacop.floats.search.SmallestMinFloat;
import org.jacop.floats.search.SplitRandomSelectFloat;
import org.jacop.floats.search.SplitSelectFloat;
import org.jacop.search.ActivityMax;
import org.jacop.search.ActivityMaxDeg;
import org.jacop.search.ActivityMin;
import org.jacop.search.ActivityMinDeg;
import org.jacop.search.AfcMax;
import org.jacop.search.AfcMaxDeg;
import org.jacop.search.AfcMin;
import org.jacop.search.AfcMinDeg;
import org.jacop.search.ComparatorVariable;
import org.jacop.search.ImpactAverage;
import org.jacop.search.ImpactBased;
import org.jacop.search.ImpactRandomTie;
import org.jacop.search.ImpactSelect;
import org.jacop.search.Impacts;
import org.jacop.search.ImpactsBase;
import org.jacop.search.Indomain;
import org.jacop.search.IndomainDefaultValue;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMedian;
import org.jacop.search.IndomainMiddle;
import org.jacop.search.IndomainMin;
import org.jacop.search.IndomainRandom;
import org.jacop.search.InputOrderSelect;
import org.jacop.search.LargestDomain;
import org.jacop.search.LargestMax;
import org.jacop.search.MaxRegret;
import org.jacop.search.MostConstrainedStatic;
import org.jacop.search.RandomSelect;
import org.jacop.search.RandomVar;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SmallestDomain;
import org.jacop.search.SmallestMax;
import org.jacop.search.SmallestMin;
import org.jacop.search.SmallestSpan;
import org.jacop.search.SplitRandomSelect;
import org.jacop.search.SplitSelect;
import org.jacop.search.VarImpactSelect;
import org.jacop.search.VarImpacts;
import org.jacop.search.WeightedDegree;
import org.jacop.search.restart.Calculator;
import org.jacop.search.restart.ConstantCalculator;
import org.jacop.search.restart.GeometricCalculator;
import org.jacop.search.restart.LinearCalculator;
import org.jacop.search.restart.LubyCalculator;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetVar;
import org.jacop.set.search.IndomainSetMax;
import org.jacop.set.search.IndomainSetMin;
import org.jacop.set.search.IndomainSetRandom;
import org.jacop.set.search.LargestUnknownElement;
import org.jacop.set.search.MaxCardDiff;
import org.jacop.set.search.MinCardDiff;
import org.jacop.set.search.OutdomainSetSelect;
import org.jacop.set.search.SetImpacts;
import org.jacop.set.search.SmallestUnknownElement;

/**
 * The part of the parser responsible for parsing search part of the flatzinc specification.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class SearchItem<T extends Var> implements ParserTreeConstants {

  final Tables dictionary;
  final Store store;

  final ArrayList<SearchItem<T>> searchSeq = new ArrayList<>();
  Var[] searchVariables;
  String searchType;
  String explore = COMPLETE;
  String indomain;
  String varSelectionHeuristic;

  boolean floatSearch;
  double precision = 0.0; // for float_search

  int ldsValue;
  int creditValue;
  int bbsValue;

  ComparatorVariable<IntVar> tieBreakingInt;
  ComparatorVariable<SetVar> tieBreakingSet;
  ComparatorVariable<FloatVar> tieBreakingFloat;

  Calculator restartCalculator;

  boolean prioritySearch;

  Map<IntVar, Integer> preferedValues;

  /** The impacts of the variables of an int or bool search with the impact heuristic. */
  private Impacts impacts;

  /** The impacts of the variables of a float search with the impact heuristic. */
  private VarImpacts<FloatVar> floatImpacts;

  /** The impacts of the variables of a set search with the impact heuristic. */
  private VarImpacts<SetVar> setImpacts;

  // Exploration and search type literals
  private static final String COMPLETE = "complete";
  private static final String SEQ_SEARCH = "seq_search";
  private static final String WARM_START = "warm_start";
  private static final String INPUT_ORDER = "input_order";
  private static final String INDOMAIN_MIN = "indomain_min";
  private static final String OUTDOMAIN_MIN = "outdomain_min";
  private static final String OUTDOMAIN_MAX = "outdomain_max";
  private static final String INDOMAIN_MAX = "indomain_max";
  // AST annotation IDs
  private static final String ANN_VECTOR = "$vector";
  private static final String ANN_EXPR = "$expr";
  // Variable selection heuristics
  private static final String RANDOM = "random";
  private static final String FIRST_FAIL = "first_fail";
  private static final String ANTI_FIRST_FAIL = "anti_first_fail";
  private static final String MOST_CONSTRAINED = "most_constrained";
  private static final String OCCURRENCE = "occurrence";
  private static final String SMALLEST = "smallest";
  private static final String LARGEST = "largest";
  private static final String IMPACT = "impact";
  private static final String DOM_W_DEG = "dom_w_deg";
  private static final String AFC_MAX = "afc_max";
  private static final String AFC_MIN = "afc_min";
  private static final String AFC_MAX_DEG = "afc_max_deg";
  private static final String AFC_MIN_DEG = "afc_min_deg";
  private static final String ACTIVITY_MAX = "activity_max";
  private static final String ACTIVITY_MIN = "activity_min";
  private static final String ACTIVITY_MAX_DEG = "activity_max_deg";
  private static final String ACTIVITY_MIN_DEG = "activity_min_deg";
  // Warning message fragments
  private static final String WARNING_EXPLORATION_USE_COMPLETE =
      "Warning: not recognized search exploration type; use \"complete\"";
  private static final String WARNING_VAR_HEURISTIC_PREFIX =
      "Warning: Not implemented variable selection heuristic \"";
  private static final String WARNING_VAR_HEURISTIC_SUFFIX = "\"; used input_order";
  private static final String WARNING_INDOMAIN_USED_MIN =
      "Warning: Not implemented indomain method \"";

  // relax and reconstruct
  IntVar[] relaxAndReconstructVariables;
  int probability;

  /**
   * It constructs search part parsing object based on dictionaries provided as well as store object
   * within which the search will take place.
   *
   * @param store the finite domain store within which the search will take place.
   * @param table the holder of all the objects present in the flatzinc file.
   */
  public SearchItem(Store store, Tables table) {
    this.dictionary = table;
    this.store = store;
  }

  /**
   * Parses search parameters from the parse tree node.
   *
   * @param node the parse tree node containing search annotations
   * @param n the index of the child node to process
   */
  /**
   * The search int_search(x, input_order, indomain_min, complete), as the model would annotate it.
   *
   * @param x the variables.
   */
  void inputOrderMin(IntVar[] x) {
    searchType = "int_search";
    searchVariables = x;
    varSelectionHeuristic = INPUT_ORDER;
    indomain = INDOMAIN_MIN;
    explore = COMPLETE;
  }

  void searchParameters(SimpleNode node, int n) {

    ASTAnnotation ann = (ASTAnnotation) node.jjtGetChild(n);
    searchType = ann.getAnnId();
    if (ANN_EXPR.equals(searchType) && "restart_none".equals(annotationIdent(ann))) {
      // restart_none has no arguments: it is read as an identifier, not as an annotation
      searchType = "restart_none";
    }

    switch (searchType) {
      case "int_search", "bool_search" -> {
        SimpleNode expr1 = (SimpleNode) ann.jjtGetChild(0);
        searchVariables = getVarArray(expr1);

        ASTAnnotation expr2 = (ASTAnnotation) ann.jjtGetChild(1);
        varSelectionHeuristic = getVarSelectHeuristic(expr2);

        ASTAnnExpr expr3 = (ASTAnnExpr) ann.jjtGetChild(2).jjtGetChild(0);
        indomain = valueChoice(((ASTScalarFlatExpr) expr3.jjtGetChild(0)).getIdent());

        explorationType(ann, 3);
      }
      case "set_search" -> {
        SimpleNode expr1 = (SimpleNode) ann.jjtGetChild(0);
        searchVariables = getSetVarArray(expr1);

        ASTAnnotation expr2 = (ASTAnnotation) ann.jjtGetChild(1);
        varSelectionHeuristic = getVarSelectHeuristic(expr2);

        ASTAnnExpr expr3 = (ASTAnnExpr) ann.jjtGetChild(2).jjtGetChild(0);
        indomain = valueChoice(((ASTScalarFlatExpr) expr3.jjtGetChild(0)).getIdent());

        explorationType(ann, 3);
      }
      case "float_search" -> {
        floatSearch = true;

        SimpleNode expr1 = (SimpleNode) ann.jjtGetChild(0);
        searchVariables = getFloatVarArray(expr1);

        ASTAnnotation expr2 = (ASTAnnotation) ann.jjtGetChild(2);
        varSelectionHeuristic = getVarSelectHeuristic(expr2);

        ASTAnnExpr expr3 = (ASTAnnExpr) ann.jjtGetChild(3).jjtGetChild(0);
        indomain = ((ASTScalarFlatExpr) expr3.jjtGetChild(0)).getIdent();

        explorationType(ann, 4);

        ASTAnnExpr expr5 = (ASTAnnExpr) ann.jjtGetChild(1).jjtGetChild(0);
        precision = annotationFloat(expr5.jjtGetChild(0));
      }
      case SEQ_SEARCH -> {
        SimpleNode body = (SimpleNode) ann.jjtGetChild(0);
        searchType = SEQ_SEARCH;

        makeVectorOfSearches(body);
      }
      case WARM_START, "warm_start_array" -> handleWarmStart(ann);
      case "priority_search" -> {
        prioritySearch = true;

        SimpleNode expr1 = (SimpleNode) ann.jjtGetChild(0);
        searchVariables = getVarArray(expr1);

        SimpleNode searches = (SimpleNode) ann.jjtGetChild(1);
        boolean[] kept = makeVectorOfSearches(searches);
        if (kept.length != searchVariables.length) {
          throw new IllegalArgumentException(
              "Error: priority_search needs one search annotation for each priority variable;"
                  + " execution aborted");
        }
        // a search with nothing to search is never selected, so its priority variable goes too
        searchVariables =
            IntStream.range(0, kept.length)
                .filter(i -> kept[i])
                .mapToObj(i -> (IntVar) searchVariables[i])
                .toArray(IntVar[]::new);

        ASTAnnotation expr2 = (ASTAnnotation) ann.jjtGetChild(2);
        varSelectionHeuristic = getVarSelectHeuristic(expr2);

        explorationType(ann, 3);
        if (!COMPLETE.equals(explore)) {
          FzConsole.printlnSearchWarningErr(WARNING_EXPLORATION_USE_COMPLETE);
          // as the warning says: an lds or credit of the priority search itself is not applied,
          // and its search is complete
          explore = COMPLETE;
        }
      }
      case "restart_none" -> {
        // no restarts: nothing to set
      }
      case "restart_constant" -> handleRestartConstant(ann);
      case "restart_linear" -> handleRestartLinear(ann);
      case "restart_luby" -> handleRestartLuby(ann);
      case "restart_geometric" -> handleRestartGeometric(ann);
      case "relax_and_reconstruct" -> {
        SimpleNode expr1 = (SimpleNode) ann.jjtGetChild(0);
        relaxAndReconstructVariables = getVarArray(expr1);
        ASTAnnExpr expr2 = (ASTAnnExpr) ann.jjtGetChild(1).jjtGetChild(0);
        probability = annotationInt(expr2.jjtGetChild(0));
      }
      case null, default ->
          FzConsole.printlnWarning("% Warning: Ignored search annotation " + searchType);
    }

    // compilation aborted.");
  }

  // the identifier of an annotation written as a bare identifier, or null
  private static String annotationIdent(ASTAnnotation ann) {
    if (ann.jjtGetNumChildren() == 1
        && ann.jjtGetChild(0).jjtGetNumChildren() == 1
        && ann.jjtGetChild(0).jjtGetChild(0) instanceof ASTScalarFlatExpr e) {
      return e.getIdent();
    }
    return null;
  }

  private void handleWarmStart(ASTAnnotation ann) {
    searchType = WARM_START;
    preferedValues = new HashMap<>();
    ArrayList<IntVar> vars = new ArrayList<>();
    int[] nearMinNearMax = new int[2];
    collectWarmStart(ann, vars, nearMinNearMax);
    searchVariables = vars.toArray(new IntVar[0]);
    varSelectionHeuristic = INPUT_ORDER;
    indomain = nearMinNearMax[0] > nearMinNearMax[1] ? INDOMAIN_MAX : INDOMAIN_MIN;
  }

  /**
   * Adds the hints of a warm_start annotation, or of every warm_start in a warm_start_array, to
   * preferedValues. A hint is only a preference, so a hint JaCoP cannot use (float and set values,
   * values outside the domain) is reported and ignored instead of aborting the run.
   */
  private void collectWarmStart(ASTAnnotation ann, List<IntVar> vars, int[] nearMinNearMax) {
    if ("warm_start_array".equals(ann.getAnnId())) {
      SimpleNode body = (SimpleNode) ann.jjtGetChild(0);
      if (Objects.equals(((ASTAnnotation) body).getAnnId(), ANN_VECTOR)) {
        for (int i = 0; i < body.jjtGetNumChildren(); i++) {
          collectWarmStart((ASTAnnotation) body.jjtGetChild(i), vars, nearMinNearMax);
        }
      }
      return;
    }
    if (!WARM_START.equals(ann.getAnnId())) {
      FzConsole.printlnWarning(
          "% Warning: Ignored annotation " + ann.getAnnId() + " in warm_start_array");
      return;
    }
    int[] values = warmStartValues((SimpleNode) ann.jjtGetChild(1));
    if (values == null) {
      FzConsole.printlnWarning(
          "% Warning: warm_start for float and set variables is not supported; ignored");
      return;
    }
    if (values.length == 0) {
      return;
    }
    IntVar[] hinted = getVarArray((SimpleNode) ann.jjtGetChild(0));
    if (hinted == null) {
      FzConsole.printlnWarning("% Warning: Not supported variables in warm_start; ignored");
      return;
    }
    if (hinted.length != values.length) {
      FzConsole.printlnWarning(
          "% Warning: warm_start has "
              + hinted.length
              + " variables and "
              + values.length
              + " values; the extra ones are ignored");
    }
    for (int i = 0; i < Math.min(hinted.length, values.length); i++) {
      addWarmStartValue(hinted[i], values[i], vars, nearMinNearMax);
    }
  }

  private void addWarmStartValue(IntVar v, int val, List<IntVar> vars, int[] nearMinNearMax) {
    if (!v.domain.contains(val)) {
      FzConsole.printlnWarning(
          "% Warning: warm_start value " + val + " is not in domain of " + v + "; ignored");
      return;
    }
    Integer previous = preferedValues.get(v);
    if (previous != null) {
      if (previous != val) {
        FzConsole.printlnWarning(
            "% Warning: Double defintion on warm_start for variable "
                + v
                + "("
                + previous
                + ", "
                + val
                + "), the first value is used.");
      }
      return;
    }
    if ((v.max() - val) > (val - v.min())) {
      nearMinNearMax[0]++;
    } else {
      nearMinNearMax[1]++;
    }
    preferedValues.put(v, val);
    vars.add(v);
  }

  /**
   * The integer (or Boolean) values of a warm_start annotation, an empty array for an empty
   * annotation, or null when the values are not integers (float or set hints).
   */
  private int[] warmStartValues(SimpleNode node) {
    String id = ((ASTAnnotation) node).getAnnId();
    if (ANN_VECTOR.equals(id)) {
      int count = node.jjtGetNumChildren();
      int[] values = new int[count];
      for (int i = 0; i < count; i++) {
        Node n = node.jjtGetChild(i).jjtGetChild(0).jjtGetChild(0);
        if (!(n instanceof ASTScalarFlatExpr e) || e.getType() == 4 || e.getType() == 5) {
          return null;
        }
        if (e.getType() == 2 && dictionary.checkInt(e.getIdent()) == null) {
          return null;
        }
        values[i] = getInt(e);
      }
      return values;
    }
    if (ANN_EXPR.equals(id)) {
      Node n = node.jjtGetChild(0).jjtGetChild(0);
      if (n instanceof ASTArrayLiteral && n.jjtGetNumChildren() == 0) {
        return new int[0];
      }
      if (n instanceof ASTScalarFlatExpr e && e.getType() == 2) {
        return dictionary.getIntArray(e.getIdent());
      }
    }
    return null;
  }

  // A number argument of an annotation: MiniZinc writes a float argument as 2.0, but other front
  // ends and hand-written FlatZinc write 2, and the getter of the other type read such a literal as
  // 0 (restart_geometric(2, 100) cut every run after its first failure). Either literal, or a
  // parameter, is read as its value; an int argument must be integral.
  private double annotationFloat(Node node) {
    if (node instanceof ASTScalarFlatExpr e) {
      switch (e.getType()) {
        case 0 -> {
          return e.getInt();
        }
        case 5 -> {
          return e.getFloat();
        }
        case 2 -> {
          Double f = dictionary.checkFloat(e.getIdent());
          if (f != null) {
            return f;
          }
          Integer i = dictionary.checkInt(e.getIdent());
          if (i != null) {
            return i;
          }
        }
        default -> {
          // not a number
        }
      }
    }
    throw new IllegalArgumentException(
        "a number is expected in search annotation, found " + node + "; execution aborted");
  }

  private int annotationInt(Node node) {
    double value = annotationFloat(node);
    if (value != Math.rint(value) || Math.abs(value) > Integer.MAX_VALUE) {
      throw new IllegalArgumentException(
          "an integer is expected in search annotation, found " + value + "; execution aborted");
    }
    return (int) value;
  }

  private void handleRestartConstant(ASTAnnotation ann) {
    ASTAnnExpr expr = (ASTAnnExpr) ann.jjtGetChild(0).jjtGetChild(0);
    int scale = annotationInt(expr.jjtGetChild(0));
    restartCalculator = new ConstantCalculator(scale);
  }

  private void handleRestartLinear(ASTAnnotation ann) {
    ASTAnnExpr expr = (ASTAnnExpr) ann.jjtGetChild(0).jjtGetChild(0);
    int scale = annotationInt(expr.jjtGetChild(0));
    restartCalculator = new LinearCalculator(scale);
  }

  private void handleRestartLuby(ASTAnnotation ann) {
    ASTAnnExpr expr = (ASTAnnExpr) ann.jjtGetChild(0).jjtGetChild(0);
    int scale = annotationInt(expr.jjtGetChild(0));
    restartCalculator = new LubyCalculator(scale);
  }

  private void handleRestartGeometric(ASTAnnotation ann) {
    ASTAnnExpr expr1 = (ASTAnnExpr) ann.jjtGetChild(0).jjtGetChild(0);
    double base = annotationFloat(expr1.jjtGetChild(0));
    ASTAnnExpr expr2 = (ASTAnnExpr) ann.jjtGetChild(1).jjtGetChild(0);
    int scale = annotationInt(expr2.jjtGetChild(0));
    restartCalculator = new GeometricCalculator(base, scale);
  }

  /**
   * Creates a vector of search items from a parse tree node.
   *
   * @param body the parse tree node containing the search vector
   * @return for each annotation of the vector, whether it was kept (searches with nothing to search
   *     are left out)
   */
  boolean[] makeVectorOfSearches(SimpleNode body) {

    if (Objects.equals(((ASTAnnotation) body).getAnnId(), ANN_VECTOR)) {

      int count = body.jjtGetNumChildren();
      boolean[] kept = new boolean[count];

      for (int i = 0; i < count; i++) {
        SearchItem<T> subSearch = new SearchItem<>(store, dictionary);

        ASTAnnotation ann = (ASTAnnotation) body.jjtGetChild(i);
        // priority_search not supported; execution aborted");

        subSearch.searchParameters(body, i);

        if (SEQ_SEARCH.equals(ann.getAnnId())) {
          // a seq_search made only of ignored annotations has nothing to search
          if (!subSearch.getSearchItems().isEmpty()) {
            searchSeq.add(subSearch);
            kept[i] = true;
          }
          continue;
        }

        if (subSearch.searchVariables != null && subSearch.searchVariables.length > 0) {
          searchSeq.add(subSearch);
          kept[i] = true;
        }
      }
      return kept;
    } else if (isEmptyArray(body)) {
      return new boolean[0];
    } else {
      throw new RuntimeException(
          "Error: Non vector definitionion in seq_search; execution aborted");
    }
  }

  // the exploration is the last argument of a search; MiniZinc's forms without it explore
  // completely
  private void explorationType(ASTAnnotation ann, int position) {
    if (ann.jjtGetNumChildren() > position) {
      explorationType((ASTAnnotation) ann.jjtGetChild(position));
    }
  }

  /**
   * Determines the exploration type from an annotation node.
   *
   * @param expr4 the annotation node containing exploration type
   */
  void explorationType(ASTAnnotation expr4) {
    switch (expr4.getAnnId()) {
      case ANN_EXPR ->
          explore = ((ASTScalarFlatExpr) expr4.jjtGetChild(0).jjtGetChild(0)).getIdent();
      case "credit" -> handleCreditExploration(expr4);
      case "lds" -> handleLdsExploration(expr4);
      case null, default ->
          throw new RuntimeException(
              "Error: not recognized search exploration type; execution aborted");
    }
  }

  private void handleCreditExploration(ASTAnnotation expr4) {
    explore = "credit";
    parseCreditValue(expr4);
    if (parseBbsValue(expr4)) {
      return;
    }
    explore = COMPLETE;
    FzConsole.printlnSearchWarningErr(WARNING_EXPLORATION_USE_COMPLETE);
  }

  private void parseCreditValue(ASTAnnotation expr4) {
    if (expr4.jjtGetNumChildren() < 2) {
      return;
    }
    if (!ANN_EXPR.equals(((ASTAnnotation) expr4.jjtGetChild(0)).getAnnId())) {
      return;
    }
    ASTAnnExpr cp = (ASTAnnExpr) expr4.jjtGetChild(0).jjtGetChild(0);
    if (cp.jjtGetNumChildren() == 1) {
      creditValue = annotationInt(cp.jjtGetChild(0));
    }
  }

  private boolean parseBbsValue(ASTAnnotation expr4) {
    if (expr4.jjtGetNumChildren() < 2) {
      return false;
    }
    ASTAnnotation bbs = (ASTAnnotation) expr4.jjtGetChild(1);
    if (bbs.getId() != JJTANNOTATION || !"bbs".equals(bbs.getAnnId())) {
      return false;
    }
    if (bbs.jjtGetChild(0).jjtGetNumChildren() != 1) {
      return false;
    }
    SimpleNode child = (SimpleNode) bbs.jjtGetChild(0).jjtGetChild(0);
    if (child.getId() != JJTANNEXPR) {
      return false;
    }
    ASTAnnExpr bv = (ASTAnnExpr) child;
    if (bv.jjtGetNumChildren() == 1) {
      bbsValue = annotationInt(bv.jjtGetChild(0));
      return true;
    }
    return false;
  }

  private void handleLdsExploration(ASTAnnotation expr4) {
    explore = "lds";
    if (parseLdsValue(expr4)) {
      return;
    }
    explore = COMPLETE;
    FzConsole.printlnSearchWarningErr(WARNING_EXPLORATION_USE_COMPLETE);
  }

  private boolean parseLdsValue(ASTAnnotation expr4) {
    if (expr4.jjtGetNumChildren() != 1) {
      return false;
    }
    if (!ANN_EXPR.equals(((ASTAnnotation) expr4.jjtGetChild(0)).getAnnId())) {
      return false;
    }
    SimpleNode child = (SimpleNode) expr4.jjtGetChild(0).jjtGetChild(0);
    if (child.getId() != JJTANNEXPR) {
      return false;
    }
    ASTAnnExpr ae = (ASTAnnExpr) child;
    if (ae.jjtGetNumChildren() == 1) {
      ldsValue = annotationInt(ae.jjtGetChild(0));
      return true;
    }
    return false;
  }

  /**
   * Parses search parameters from multiple annotations.
   *
   * @param node the parse tree node containing multiple search annotations
   * @param n the index parameter (currently unused)
   */
  void searchParametersForSeveralAnnotations(SimpleNode node, int n) {

    int count = node.jjtGetNumChildren();

    for (int i = 0; i < count - 1; i++) {
      SearchItem<T> subSearch = new SearchItem<>(store, dictionary);
      subSearch.searchParameters(node, i);

      if (searchType == null && WARM_START.equals(subSearch.searchType)) {
        searchSeq.addFirst(subSearch);
      } else {
        searchSeq.add(subSearch);
      }
    }

    searchType = SEQ_SEARCH;
  }

  /**
   * Creates a select choice point for warm start search.
   *
   * @return the select choice point for warm start
   */
  SelectChoicePoint<IntVar> getWarmStartSelect() {

    Indomain<IntVar> indom =
        INDOMAIN_MIN.equals(indomain)
            ? new IndomainDefaultValue<>(preferedValues, new IndomainMin<>())
            : new IndomainDefaultValue<>(preferedValues, new IndomainMax<>());
    ArrayList<IntVar> sv = new ArrayList<>();
    for (Var searchVariable : searchVariables) {
      if (preferedValues.containsKey(searchVariable)) {
        sv.add((IntVar) searchVariable);
      }
    }
    IntVar[] searchVars;
    if (sv.isEmpty()) {
      searchVars = new IntVar[1];
      searchVars[0] = dictionary.getConstant(0); // needed for SimpleSelect to not fail
    } else {
      searchVars = sv.toArray(new IntVar[0]);
    }

    ComparatorsVar<IntVar> vs = getVarSelect();
    ComparatorVariable<IntVar> varSel = vs.getVarSel();

    return new SimpleSelect<>(searchVars, varSel, indom);
  }

  /**
   * Creates a select choice point for integer variable search.
   *
   * @return the select choice point for integer variables
   */
  SelectChoicePoint<IntVar> getIntSelect() {
    SelectChoicePoint<IntVar> select = intSelect();
    // impact learns from the decisions of the selection that orders by it
    return impacts != null && IMPACT.equals(varSelectionHeuristic)
        ? new ImpactSelect<>(impacts, select)
        : select;
  }

  /**
   * Adds the impacts of this search and of the searches in its sequence that use the impact
   * heuristic.
   *
   * @param into the list the impacts are added to
   */
  void collectImpacts(List<ImpactsBase> into) {
    if (impacts != null) {
      into.add(impacts);
    }
    if (floatImpacts != null) {
      into.add(floatImpacts);
    }
    if (setImpacts != null) {
      into.add(setImpacts);
    }
    for (SearchItem<T> s : searchSeq) {
      s.collectImpacts(into);
    }
  }

  /**
   * The impacts of the search variables, made at the first use (Refalo, CP 2004; see {@link
   * Impacts}).
   */
  private Impacts impacts() {
    if (impacts == null) {
      impacts = new Impacts(copyToIntVarArray());
    }
    return impacts;
  }

  /**
   * How the impact heuristic breaks ties between variables of equivalent impact, the system
   * property {@code org.jacop.fz.impactTie}: {@code degree} (default) the most constrained variable
   * first, then the first in the annotation; {@code degree-random} the most constrained first, the
   * ties left at random; {@code random} at random, as in Refalo's paper (Section 5.3). On the
   * impact-rewritten wide-quick instances at 240 s neither random order helped: random 32 to 29
   * solved with --lcg off (total time 1.077), degree-random 32 to 32 (1.011) with --lcg off and 42
   * to 42 (1.016) under lazy clause generation (osolpro benchmarks/impact-search).
   */
  static final String IMPACT_TIE = System.getProperty("org.jacop.fz.impactTie", "degree");

  private static <V extends Var> ComparatorVariable<V> impactTie(ImpactsBase impacts) {
    return switch (IMPACT_TIE) {
      case RANDOM -> new ImpactRandomTie<>(impacts);
      case "degree-random" -> new ImpactRandomTie<>(impacts, new MostConstrainedStatic<>());
      default -> new MostConstrainedStatic<>();
    };
  }

  private VarImpacts<FloatVar> floatImpacts() {
    if (floatImpacts == null) {
      floatImpacts = FloatImpacts.of(copyToFloatVarArray());
    }
    return floatImpacts;
  }

  private VarImpacts<SetVar> setImpacts() {
    if (setImpacts == null) {
      setImpacts = SetImpacts.of(copyToSetVarArray());
    }
    return setImpacts;
  }

  private SetVar[] copyToSetVarArray() {
    SetVar[] searchVars = new SetVar[searchVariables.length];
    for (int i = 0; i < searchVariables.length; i++) {
      searchVars[i] = (SetVar) searchVariables[i];
    }
    return searchVars;
  }

  private SelectChoicePoint<IntVar> intSelect() {

    if (RANDOM.equals(varSelectionHeuristic)) {
      Indomain<IntVar> indom = getIndomain(indomain);
      return new RandomSelect<>(copyToIntVarArray(), indom);
    }

    ComparatorsVar<IntVar> vs = getVarSelect();
    ComparatorVariable<IntVar> varSel = vs.getVarSel();
    ComparatorVariable<IntVar> tieBreaking =
        tieBreakingInt == null ? vs.getTieSel() : tieBreakingInt;
    IntVar[] searchVars = copyToIntVarArray();

    SelectChoicePoint<IntVar> splitSelect =
        getIntSelectForSplitIndomain(searchVars, varSel, tieBreaking);
    if (splitSelect != null) {
      return splitSelect;
    }
    if (INPUT_ORDER.equals(varSelectionHeuristic)) {
      return new InputOrderSelect<>(store, (IntVar[]) searchVariables, getIndomain(indomain));
    }
    Indomain<IntVar> indom = getIndomain(indomain);
    if (tieBreaking == null) {
      return new SimpleSelect<>((IntVar[]) searchVariables, varSel, indom);
    }
    return new SimpleSelect<>((IntVar[]) searchVariables, varSel, tieBreaking, indom);
  }

  private IntVar[] copyToIntVarArray() {
    IntVar[] searchVars = new IntVar[searchVariables.length];
    for (int i = 0; i < searchVariables.length; i++) {
      searchVars[i] = (IntVar) searchVariables[i];
    }
    return searchVars;
  }

  private SelectChoicePoint<IntVar> getIntSelectForSplitIndomain(
      IntVar[] searchVars,
      ComparatorVariable<IntVar> varSel,
      ComparatorVariable<IntVar> tieBreaking) {
    if ("indomain_split".equals(indomain)) {
      return tieBreaking == null
          ? new SplitSelect<>(searchVars, varSel, new IndomainMiddle<>())
          : new SplitSelect<>(searchVars, varSel, tieBreaking, new IndomainMiddle<>());
    }
    if ("indomain_split_random".equals(indomain)) {
      return tieBreaking == null
          ? new SplitRandomSelect<>(searchVars, varSel, new IndomainMiddle<>())
          : new SplitRandomSelect<>(searchVars, varSel, tieBreaking, new IndomainMiddle<>());
    }
    if ("indomain_reverse_split".equals(indomain)) {
      SplitSelect<IntVar> sel =
          tieBreaking == null
              ? new SplitSelect<>(searchVars, varSel, new IndomainMiddle<>())
              : new SplitSelect<>(searchVars, varSel, tieBreaking, new IndomainMiddle<>());
      sel.leftFirst = false;
      return sel;
    }
    if (OUTDOMAIN_MAX.equals(indomain)) {
      return tieBreaking == null
          ? new SplitSelect<>(searchVars, varSel, new IndomainMax<>())
          : new SplitSelect<>(searchVars, varSel, tieBreaking, new IndomainMax<>());
    }
    if (OUTDOMAIN_MIN.equals(indomain)) {
      SplitSelect<IntVar> sel =
          tieBreaking == null
              ? new SplitSelect<>(searchVars, varSel, new IndomainMin<>())
              : new SplitSelect<>(searchVars, varSel, tieBreaking, new IndomainMin<>());
      sel.leftFirst = false;
      return sel;
    }
    return null;
  }

  /**
   * Creates a select choice point for float variable search.
   *
   * @return the select choice point for float variables
   */
  SelectChoicePoint<FloatVar> getFloatSelect() {

    ComparatorsVar<FloatVar> vs = getFloatVarSelect();
    ComparatorVariable<FloatVar> varSel = vs.getVarSel();
    ComparatorVariable<FloatVar> tieBreaking =
        tieBreakingFloat == null ? vs.getTieSel() : tieBreakingFloat;
    FloatVar[] searchVars = copyToFloatVarArray();

    SelectChoicePoint<FloatVar> select =
        createFloatSelectForIndomain(searchVars, varSel, tieBreaking);
    // impact learns from the decisions of the selection that orders by it
    return floatImpacts != null && IMPACT.equals(varSelectionHeuristic)
        ? new VarImpactSelect<>(floatImpacts, select, null)
        : select;
  }

  private FloatVar[] copyToFloatVarArray() {
    FloatVar[] searchVars = new FloatVar[searchVariables.length];
    for (int i = 0; i < searchVariables.length; i++) {
      searchVars[i] = (FloatVar) searchVariables[i];
    }
    return searchVars;
  }

  private SelectChoicePoint<FloatVar> createFloatSelectForIndomain(
      FloatVar[] searchVars,
      ComparatorVariable<FloatVar> varSel,
      ComparatorVariable<FloatVar> tieBreaking) {
    return switch (indomain) {
      case "indomain_split" -> createSplitSelectFloat(searchVars, varSel, tieBreaking);
      case "indomain_split_random" -> createSplitRandomSelectFloat(searchVars, varSel, tieBreaking);
      case "indomain_reverse_split" ->
          createReverseSplitSelectFloat(searchVars, varSel, tieBreaking);
      case null, default ->
          throw new IllegalArgumentException(
              "Wrong parameters for float_search. Only indomain_split, indomain_reverse_split or indomain_split_random are allowed.");
    };
  }

  private SelectChoicePoint<FloatVar> createSplitSelectFloat(
      FloatVar[] searchVars,
      ComparatorVariable<FloatVar> varSel,
      ComparatorVariable<FloatVar> tieBreaking) {
    return tieBreaking == null
        ? new SplitSelectFloat<>(store, searchVars, varSel)
        : new SplitSelectFloat<>(store, searchVars, varSel, tieBreaking);
  }

  private SelectChoicePoint<FloatVar> createSplitRandomSelectFloat(
      FloatVar[] searchVars,
      ComparatorVariable<FloatVar> varSel,
      ComparatorVariable<FloatVar> tieBreaking) {
    return tieBreaking == null
        ? new SplitRandomSelectFloat<>(store, searchVars, varSel)
        : new SplitRandomSelectFloat<>(store, searchVars, varSel, tieBreaking);
  }

  private SelectChoicePoint<FloatVar> createReverseSplitSelectFloat(
      FloatVar[] searchVars,
      ComparatorVariable<FloatVar> varSel,
      ComparatorVariable<FloatVar> tieBreaking) {
    SplitSelectFloat<FloatVar> sel =
        tieBreaking == null
            ? new SplitSelectFloat<>(store, searchVars, varSel)
            : new SplitSelectFloat<>(store, searchVars, varSel, tieBreaking);
    sel.leftFirst = false;
    return sel;
  }

  /**
   * Creates a select choice point for set variable search.
   *
   * @return the select choice point for set variables
   */
  SelectChoicePoint<SetVar> getSetSelect() {

    ComparatorsVar<SetVar> vs = getSetVarSelect();
    ComparatorVariable<SetVar> varSel = vs.getVarSel();
    ComparatorVariable<SetVar> tieBreaking =
        tieBreakingSet == null ? vs.getTieSel() : tieBreakingSet;

    Indomain<SetVar> indom = getIndomain4Set(indomain);
    SetVar[] searchVars = copyToSetVarArray();

    SelectChoicePoint<SetVar> select;
    if (OUTDOMAIN_MIN.equals(indomain) || OUTDOMAIN_MAX.equals(indomain)) {
      // the element out of the set first, as Gecode's SET_VAL_MIN_EXC and SET_VAL_MAX_EXC
      select =
          tieBreaking == null
              ? new OutdomainSetSelect<>(searchVars, varSel, indom)
              : new OutdomainSetSelect<>(searchVars, varSel, tieBreaking, indom);
    } else if (tieBreaking == null) {
      select = new SimpleSelect<>(searchVars, varSel, indom);
    } else {
      select = new SimpleSelect<>(searchVars, varSel, tieBreaking, indom);
    }
    // impact learns from the decisions of the selection that orders by it
    return setImpacts != null && IMPACT.equals(varSelectionHeuristic)
        ? new VarImpactSelect<>(setImpacts, select, SetImpacts::inSet)
        : select;
  }

  /**
   * Returns the value choice of a search annotation, with the MiniZinc value choice {@code
   * indomain} (assign values in ascending order) read as {@code indomain_min} instead of being
   * reported as not implemented.
   *
   * @param choice the value choice of the annotation
   * @return the value choice used by the searches
   */
  static String valueChoice(String choice) {
    return "indomain".equals(choice) ? INDOMAIN_MIN : choice;
  }

  /**
   * Returns the indomain heuristic for set variables.
   *
   * @param indomain the name of the indomain heuristic
   * @return the indomain heuristic for set variables
   */
  Indomain<SetVar> getIndomain4Set(String indomain) {

    if (indomain == null) {
      return new IndomainSetMin<>();
    } else {
      return switch (indomain) {
        case INDOMAIN_MIN, OUTDOMAIN_MIN -> new IndomainSetMin<>();
        case INDOMAIN_MAX, OUTDOMAIN_MAX -> new IndomainSetMax<>();
        case "indomain_random" -> new IndomainSetRandom<>();
        default -> {
          FzConsole.printlnSearchWarningErr(
              WARNING_INDOMAIN_USED_MIN + indomain + "\"; used indomain_min");
          yield new IndomainSetMin<>();
        }
      };
    }
  }

  /**
   * Returns the indomain heuristic for integer variables.
   *
   * @param indomain the name of the indomain heuristic
   * @return the indomain heuristic for integer variables
   */
  Indomain<IntVar> getIndomain(String indomain) {
    if (indomain == null) {
      return new IndomainMin<>();
    } else {
      return switch (indomain) {
        case INDOMAIN_MIN -> new IndomainMin<>();
        case INDOMAIN_MAX -> new IndomainMax<>();
        case "indomain_middle" -> new IndomainMiddle<>();
        case "indomain_median" -> new IndomainMedian<>();
        case "indomain_random" -> new IndomainRandom<>();
        default -> {
          FzConsole.printlnSearchWarningErr(
              WARNING_INDOMAIN_USED_MIN + indomain + "\"; used indomain_min");
          yield new IndomainMin<>();
        }
      };
    }
  }

  /**
   * How {@code first_fail} breaks the ties between variables with the fewest values, the system
   * property {@code org.jacop.fz.firstFailTie}: {@code none} (default) takes the first in the
   * annotation's order, {@code span} the smallest max - min + 1 ({@link SmallestSpan}). The
   * variable chosen always has the smallest domain, as {@code first_fail} asks; only the order
   * among equally small domains changes, and only when they have holes. With {@code span}, the
   * fixed search of the 25x25 sudokus of sudoku_opt (MiniZinc Challenge 2022) makes the tree of
   * OR-Tools CP-SAT's fixed search (p23: 668k to 74k failures); on the wide benchmark set it makes
   * 18 of the 102 instances it reaches worse and 9 better at 600 s (osolpro benchmarks/sudoku-opt),
   * so it is off.
   */
  static final String FIRST_FAIL_TIE = System.getProperty("org.jacop.fz.firstFailTie", "none");

  private static ComparatorVariable<IntVar> firstFailTie() {
    return switch (FIRST_FAIL_TIE) {
      case "span" -> new SmallestSpan<>();
      default -> null;
    };
  }

  /**
   * Gets the variable selection comparator for integer variables.
   *
   * @return the comparator for variable selection
   */
  public ComparatorsVar<IntVar> getVarSelect() {

    if (varSelectionHeuristic == null) {
      return new ComparatorsVar<>(null);
    } else {
      return switch (varSelectionHeuristic) {
        case INPUT_ORDER -> new ComparatorsVar<>(null);
        case RANDOM -> new ComparatorsVar<>(new RandomVar<>());
        case FIRST_FAIL -> new ComparatorsVar<>(new SmallestDomain<>(), firstFailTie());
        case ANTI_FIRST_FAIL -> new ComparatorsVar<>(new LargestDomain<>());
        case MOST_CONSTRAINED ->
            new ComparatorsVar<>(new SmallestDomain<>(), new MostConstrainedStatic<>());
        case OCCURRENCE -> new ComparatorsVar<>(new MostConstrainedStatic<>());
        case SMALLEST -> new ComparatorsVar<>(new SmallestMin<>());
        case LARGEST -> new ComparatorsVar<>(new LargestMax<>());
        case "max_regret" -> new ComparatorsVar<>(new MaxRegret<>());
        case IMPACT ->
            // Impact-Based Search (Refalo, CP 2004): the impacts are learned by the ImpactSelect
            // that getIntSelect wraps around the selection
            new ComparatorsVar<>(new ImpactBased<>(impacts()), impactTie(impacts));
        case DOM_W_DEG -> new ComparatorsVar<>(new WeightedDegree<>(store));
        case "smallest_max" -> new ComparatorsVar<>(new SmallestMax<>(), new SmallestDomain<>());
        case "smallest_most_constrained" ->
            new ComparatorsVar<>(new SmallestMin<>(), new MostConstrainedStatic<>());
        case "smallest_first_fail" ->
            new ComparatorsVar<>(new SmallestMin<>(), new SmallestDomain<>());
        case AFC_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMax<>(store));
        case AFC_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMin<>(store));
        case AFC_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMaxDeg<>(store));
        case AFC_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMinDeg<>(store));
        case ACTIVITY_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMax<>(store));
        case ACTIVITY_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMin<>(store));
        case ACTIVITY_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMaxDeg<>(store));
        case ACTIVITY_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMinDeg<>(store));
        default -> {
          FzConsole.printlnSearchWarningErr(
              WARNING_VAR_HEURISTIC_PREFIX + varSelectionHeuristic + WARNING_VAR_HEURISTIC_SUFFIX);

          yield new ComparatorsVar<>(null);
        }
      };
    }
  }

  /**
   * Gets the variable selection comparator for float variables.
   *
   * @return the comparator for float variable selection
   */
  public ComparatorsVar<FloatVar> getFloatVarSelect() {

    if (varSelectionHeuristic == null) {
      return new ComparatorsVar<>(null);
    } else {
      return switch (varSelectionHeuristic) {
        case INPUT_ORDER -> new ComparatorsVar<>(null);
        case FIRST_FAIL -> new ComparatorsVar<>(new SmallestDomainFloat<>());
        case ANTI_FIRST_FAIL -> new ComparatorsVar<>(new LargestDomainFloat<>());
        case MOST_CONSTRAINED ->
            new ComparatorsVar<>(new SmallestDomainFloat<>(), new MostConstrainedStatic<>());
        case OCCURRENCE -> new ComparatorsVar<>(new MostConstrainedStatic<>());
        case SMALLEST -> new ComparatorsVar<>(new SmallestMinFloat<>());
        case LARGEST -> new ComparatorsVar<>(new LargestMaxFloat<>());
        case "max_regret" -> new ComparatorsVar<>(new MaxRegretFloat<>());
        case DOM_W_DEG -> new ComparatorsVar<>(new WeightedDegree<>(store));
        case IMPACT ->
            // Impact-Based Search (Refalo, CP 2004) over the average impact of the decisions on a
            // float variable, learned by the VarImpactSelect that getFloatSelect wraps
            new ComparatorsVar<>(new ImpactAverage<>(floatImpacts()), impactTie(floatImpacts));
        case AFC_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMax<>(store));
        case AFC_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMaxDeg<>(store));
        case AFC_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMin<>(store));
        case AFC_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMinDeg<>(store));
        case ACTIVITY_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMax<>(store));
        case ACTIVITY_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMaxDeg<>(store));
        case ACTIVITY_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMin<>(store));
        case ACTIVITY_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMinDeg<>(store));
        // for FloatVar's getSize() is not defined :(
        // afc*_deg and activity*_deg cannot be used
        case RANDOM -> new ComparatorsVar<>(new RandomVar<>());
        default -> {
          FzConsole.printlnSearchWarningErr(
              WARNING_VAR_HEURISTIC_PREFIX + varSelectionHeuristic + WARNING_VAR_HEURISTIC_SUFFIX);

          yield new ComparatorsVar<>(null);
        }
      };
    }
  }

  /**
   * Returns variable selection comparators for set variables.
   *
   * @return the variable selection comparators for set variables
   */
  ComparatorsVar<SetVar> getSetVarSelect() {

    if (varSelectionHeuristic == null) {
      return new ComparatorsVar<>(null);
    } else {
      return switch (varSelectionHeuristic) {
        case INPUT_ORDER -> new ComparatorsVar<>(null);
        case FIRST_FAIL -> new ComparatorsVar<>(new MinCardDiff<>());
        // the smallest and largest undecided element, as Gecode's SET_VAR_MIN_MIN and
        // SET_VAR_MAX_MAX
        case SMALLEST -> new ComparatorsVar<>(new SmallestUnknownElement<>());
        case OCCURRENCE -> new ComparatorsVar<>(new MostConstrainedStatic<>());
        case ANTI_FIRST_FAIL -> new ComparatorsVar<>(new MaxCardDiff<>());
        case DOM_W_DEG -> new ComparatorsVar<>(new WeightedDegree<>(store));
        case IMPACT ->
            // Impact-Based Search (Refalo, CP 2004) over the average impact of the decisions on a
            // set variable, learned by the VarImpactSelect that getSetSelect wraps
            new ComparatorsVar<>(new ImpactAverage<>(setImpacts()), impactTie(setImpacts));
        case AFC_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMax<>(store));
        case AFC_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMin<>(store));
        case AFC_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMaxDeg<>(store));
        case AFC_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new AfcMinDeg<>(store));
        case ACTIVITY_MAX ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMax<>(store));
        case ACTIVITY_MIN ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMin<>(store));
        case ACTIVITY_MAX_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMaxDeg<>(store));
        case ACTIVITY_MIN_DEG ->
            // does not follow flatzinc standard (JaCoP specific) ;)
            new ComparatorsVar<>(new ActivityMinDeg<>(store));
        // the fewest undecided elements, ties to the most constraints
        case MOST_CONSTRAINED ->
            new ComparatorsVar<>(new MinCardDiff<>(), new MostConstrainedStatic<>());
        case LARGEST -> new ComparatorsVar<>(new LargestUnknownElement<>());
        case RANDOM -> new ComparatorsVar<>(new RandomVar<>());
        default -> {
          FzConsole.printlnSearchWarningErr(
              WARNING_VAR_HEURISTIC_PREFIX + varSelectionHeuristic + WARNING_VAR_HEURISTIC_SUFFIX);

          yield new ComparatorsVar<>(null);
        }
      };
    }
  }

  /**
   * Retrieves an integer variable from a scalar flat expression node.
   *
   * @param node the scalar flat expression node
   * @return the integer variable
   */
  IntVar getVariable(ASTScalarFlatExpr node) {
    if (node.getType() == 0 || node.getType() == 1) { // int or bool constant
      return dictionary.getConstant(node.getInt());
    } else if (node.getType() == 2) { // ident
      IntVar v = dictionary.getVariable(node.getIdent());
      // a parameter in the array is a constant, as a literal is
      Integer c = v == null ? dictionary.checkInt(node.getIdent()) : null;
      return c != null ? dictionary.getConstant(c) : v;
    } else if (node.getType() == 3) { // array access
      IntVar[] a = dictionary.getVariableArray(node.getIdent());
      if (node.getInt() >= a.length || node.getInt() < 0) {
        throw new IllegalArgumentException(
            "Index out of bound for " + node.getIdent() + "[" + node.getInt() + "]");
      } else {
        return a[node.getInt()];
      }
    } else {
      throw new IllegalArgumentException("Wrong parameter " + node);
    }
  }

  /**
   * Retrieves a float variable from a scalar flat expression node.
   *
   * @param node the scalar flat expression node
   * @return the float variable
   */
  FloatVar getFloatVariable(ASTScalarFlatExpr node) {
    if (node.getType() == 5) { // float
      return new FloatVar(store, node.getFloat(), node.getFloat());
    } else if (node.getType() == 2) { // ident
      FloatVar v = dictionary.getFloatVariable(node.getIdent());
      // a parameter in the array is a constant, as a literal is
      Double c = v == null ? dictionary.checkFloat(node.getIdent()) : null;
      return c != null ? dictionary.getFloatConstant(c) : v;
    } else if (node.getType() == 3) { // array access
      if (node.getInt() > dictionary.getVariableFloatArray(node.getIdent()).length
          || node.getInt() < 0) {
        throw new IllegalArgumentException(
            "Index out of bound for " + node.getIdent() + "[" + node.getInt() + "]");
      } else {
        return dictionary.getVariableFloatArray(node.getIdent())[node.getInt()];
      }
    } else {
      throw new IllegalArgumentException("Wrong parameter " + node);
    }
  }

  /**
   * Gets an integer value from a scalar flat expression node.
   *
   * @param node the AST scalar flat expression node
   * @return the integer value
   */
  public int getInt(ASTScalarFlatExpr node) {

    if (node.getType() == 0) { // int
      return node.getInt();
    }
    if (node.getType() == 1) { // bool
      return node.getInt();
    } else if (node.getType() == 2) { // ident
      return dictionary.getInt(node.getIdent());
    } else if (node.getType() == 3) { // array access
      int[] intTable = dictionary.getIntArray(node.getIdent());
      if (intTable == null) {
        throw new IllegalArgumentException("getInt: Table not present " + node);
      } else if (node.getInt() < 0 || node.getInt() >= intTable.length) {
        throw new IllegalArgumentException(
            "Index out of bound for " + node.getIdent() + "[" + (node.getInt() + 1) + "]");
      } else {
        return intTable[node.getInt()];
      }
    } else {
      throw new IllegalArgumentException("getInt: Wrong parameter " + node);
    }
  }

  /**
   * The scalar inside an element of an annotation's variable array. MiniZinc before 2.9 writes
   * Boolean variables of an int_search as bool2int(b); the 0/1 variable b stands for its value.
   */
  private static ASTScalarFlatExpr scalarOf(SimpleNode n) {
    Node child = n;
    while (!(child instanceof ASTScalarFlatExpr) && child.jjtGetNumChildren() == 1) {
      if (child instanceof ASTAnnExpr e && e.idPresent() && !"bool2int".equals(e.getIdent())) {
        break;
      }
      child = child.jjtGetChild(0);
    }
    if (!(child instanceof ASTScalarFlatExpr scalar)) {
      throw new IllegalArgumentException("Wrong element of a variable array: " + child);
    }
    return scalar;
  }

  /**
   * Retrieves an array of integer variables from a parse tree node.
   *
   * @param node the parse tree node
   * @return the array of integer variables
   */
  IntVar[] getVarArray(SimpleNode node) {

    if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_VECTOR)) {
      int count = node.jjtGetNumChildren();
      IntVar[] aa = new IntVar[count];
      for (int i = 0; i < count; i++) {
        SimpleNode n = (SimpleNode) node.jjtGetChild(i).jjtGetChild(0);
        aa[i] = getVariable(scalarOf(n));
      }
      return aa;
    } else if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_EXPR)) {
      ASTAnnExpr m = (ASTAnnExpr) node.jjtGetChild(0);
      if ("ArrayLiteral".equals(m.jjtGetChild(0).toString())
          && m.jjtGetChild(0).jjtGetNumChildren() == 0) {
        // enpty vector
        return new IntVar[0];
      }

      SimpleNode n = (SimpleNode) node.jjtGetChild(0).jjtGetChild(0);

      if (((ASTScalarFlatExpr) n).getType() == 2) { // ident
        String ident = ((ASTScalarFlatExpr) n).getIdent();
        IntVar[] a = dictionary.getVariableArray(ident);
        // an empty array of another type stands for an empty one of this type
        return a == null && dictionary.isEmptyArray(ident) ? new IntVar[0] : a;
      } else {
        throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
      }
    } else {
      throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
    }
  }

  /** Whether an annotation argument is the empty array literal []. */
  private static boolean isEmptyArray(SimpleNode node) {
    if (!Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_EXPR)) {
      return false;
    }
    Node m = node.jjtGetChild(0);
    return m.jjtGetNumChildren() == 1
        && m.jjtGetChild(0) instanceof ASTArrayLiteral
        && m.jjtGetChild(0).jjtGetNumChildren() == 0;
  }

  /**
   * Retrieves an array of float variables from a parse tree node.
   *
   * @param node the parse tree node
   * @return the array of float variables
   */
  FloatVar[] getFloatVarArray(SimpleNode node) {

    if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_VECTOR)) {
      int count = node.jjtGetNumChildren();
      FloatVar[] aa = new FloatVar[count];
      for (int i = 0; i < count; i++) {
        SimpleNode n = (SimpleNode) node.jjtGetChild(i).jjtGetChild(0);
        ASTScalarFlatExpr child = (ASTScalarFlatExpr) n.jjtGetChild(0);
        FloatVar el = getFloatVariable(child);
        aa[i] = el;
      }
      return aa;
    } else if (isEmptyArray(node)) {
      return new FloatVar[0];
    } else if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_EXPR)) {
      SimpleNode n = (SimpleNode) node.jjtGetChild(0).jjtGetChild(0);
      if (((ASTScalarFlatExpr) n).getType() == 2) { // ident
        return dictionary.getVariableFloatArray(((ASTScalarFlatExpr) n).getIdent());
      } else {
        throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
      }
    } else {
      throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
    }
  }

  /**
   * Retrieves a set variable from a scalar flat expression node.
   *
   * @param node the scalar flat expression node
   * @return the set variable
   */
  SetVar getSetVariable(ASTScalarFlatExpr node) {
    if (node.getType() == 2) { // ident
      SetVar v = dictionary.getSetVariable(node.getIdent());
      // a parameter in the array is a fixed set, as a literal is
      IntDomain c = v == null ? dictionary.getSet(node.getIdent()) : null;
      return c != null ? new SetVar(store, new BoundSetDomain(c, c)) : v;
    } else if (node.getType() == 3) { // array access
      return dictionary.getSetVariableArray(node.getIdent())[node.getInt()];
    } else {
      throw new IllegalArgumentException("Wrong parameter on list of search set variables" + node);
    }
  }

  /**
   * Retrieves an array of set variables from a parse tree node.
   *
   * @param node the parse tree node
   * @return the array of set variables
   */
  SetVar[] getSetVarArray(SimpleNode node) {

    if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_VECTOR)) {
      int count = node.jjtGetNumChildren();
      SetVar[] aa = new SetVar[count];
      for (int i = 0; i < count; i++) {
        SimpleNode n = (SimpleNode) node.jjtGetChild(i).jjtGetChild(0);
        if (((SimpleNode) n.jjtGetChild(0)).getId() == JJTSETLITERAL) {
          SetVar el =
              new SetVar(
                  store); // ground set already defined on variable list; define empty set for
          // search
          aa[i] = el;
        } else {
          ASTScalarFlatExpr child = (ASTScalarFlatExpr) n.jjtGetChild(0);
          SetVar el = getSetVariable(child);
          aa[i] = el;
        }
      }
      return aa;
    } else if (isEmptyArray(node)) {
      return new SetVar[0];
    } else if (Objects.equals(((ASTAnnotation) node).getAnnId(), ANN_EXPR)) {
      SimpleNode n = (SimpleNode) node.jjtGetChild(0).jjtGetChild(0);
      if (((ASTScalarFlatExpr) n).getType() == 2) { // ident
        return dictionary.getSetVariableArray(((ASTScalarFlatExpr) n).getIdent());
      } else {
        throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
      }
    } else {
      throw new IllegalArgumentException("Wrong type of variable array; compilation aborted.");
    }
  }

  /**
   * Returns the search type.
   *
   * @return the search type
   */
  public String type() {
    return searchType;
  }

  /**
   * Sets the search type.
   *
   * @param st the search type to set
   */
  public void setSearchType(String st) {
    searchType = st;
  }

  /**
   * Returns the exploration strategy.
   *
   * @return the exploration strategy
   */
  public String exploration() {
    return explore;
  }

  /**
   * Returns the indomain heuristic name.
   *
   * @return the indomain heuristic name
   */
  public String indomain() {
    return indomain;
  }

  /**
   * Returns the variable selection heuristic name.
   *
   * @return the variable selection heuristic name
   */
  public String varSelection() {
    return varSelectionHeuristic;
  }

  /**
   * Returns the search variables.
   *
   * @return the array of search variables
   */
  public Var[] vars() {
    return searchVariables;
  }

  /**
   * Returns the list of sub-search items.
   *
   * @return the list of search items
   */
  ArrayList<SearchItem<T>> getSearchItems() {
    return searchSeq;
  }

  /**
   * Extracts the variable selection heuristic from an annotation.
   *
   * @param expr the annotation expression
   * @return the variable selection heuristic name
   */
  public String getVarSelectHeuristic(ASTAnnotation expr) {

    if (ANN_EXPR.equals(expr.getAnnId())) {
      return ((ASTScalarFlatExpr) expr.jjtGetChild(0).jjtGetChild(0)).getIdent();
    }
    if (expr.getId() == JJTANNOTATION && "tiebreak".equals(expr.getAnnId())) {
      return getVarSelectHeuristicFromTiebreak(expr);
    }
    throw new IllegalArgumentException(
        "Not supported Variable selection annotation; compilation aborted.");
  }

  private String getVarSelectHeuristicFromTiebreak(ASTAnnotation expr) {
    if (!Objects.equals(((ASTAnnotation) expr.jjtGetChild(0)).getAnnId(), ANN_VECTOR)) {
      throw new IllegalArgumentException(
          "Not supported Variable selection annotation; compilation aborted.");
    }
    int count = expr.jjtGetChild(0).jjtGetNumChildren();
    if (count < 2) {
      throw new IllegalArgumentException(
          "tiebreak annotation must have two variable selection methods; compilation aborted.");
    }
    String varSel1 =
        ((ASTScalarFlatExpr) expr.jjtGetChild(0).jjtGetChild(0).jjtGetChild(0).jjtGetChild(0))
            .getIdent();
    varSelectionHeuristic =
        ((ASTScalarFlatExpr) expr.jjtGetChild(0).jjtGetChild(1).jjtGetChild(0).jjtGetChild(0))
            .getIdent();
    applyTieBreakTieBreaking();
    if (count > 2) {
      FzConsole.printlnSearchWarningErr(
          "% Warning: tiebreak annotation uses only two variable selection methods, the rest is ignored");
    }
    return varSel1;
  }

  private void applyTieBreakTieBreaking() {
    if ("int_search".equals(searchType) || "bool_search".equals(searchType)) {
      tieBreakingInt = getVarSelect().getVarSel();
    } else if ("set_search".equals(searchType)) {
      tieBreakingSet = getSetVarSelect().getVarSel();
    } else if ("float_search".equals(searchType)) {
      tieBreakingFloat = getFloatVarSelect().getVarSel();
    } else if ("priority_search".equals(searchType)) {
      tieBreakingInt = getVarSelect().getVarSel();
    }
  }

  /**
   * Adds a search item to the sequence.
   *
   * @param si the search item to add
   */
  public void addSearch(SearchItem<T> si) {
    searchSeq.add(si);
  }

  /**
   * Returns the size of the search sequence.
   *
   * @return the number of search items in the sequence
   */
  public int searchSeqSize() {
    return searchSeq.size();
  }

  /** {@inheritDoc} */
  @Override
  public String toString() {
    StringBuilder s = new StringBuilder();
    if (searchType == null) {
      s.append("default_search\n");
    } else if (searchSeq.isEmpty()) {
      appendSingleSearchToString(s);
    } else if (prioritySearch) {
      appendPrioritySearchToString(s);
    } else {
      appendSeqSearchToString(s);
    }
    return s.toString();
  }

  private void appendSingleSearchToString(StringBuilder s) {
    s.append(searchType).append("(");
    if (searchVariables == null) {
      s.append("[]");
    } else {
      s.append("array1d(1..")
          .append(searchVariables.length)
          .append(", ")
          .append(Arrays.asList(searchVariables));
      if (WARM_START.equals(searchType)) {
        s.append(", ").append(preferedValues);
      }
    }
    s.append(", ")
        .append(varSelectionHeuristic)
        .append(", ")
        .append(indomain)
        .append(", ")
        .append(explore)
        .append(")");
    if (floatSearch) {
      s.append(", ").append(precision);
    }
  }

  private void appendPrioritySearchToString(StringBuilder s) {
    s.append("priority_search(");
    s.append("array1d(1..")
        .append(searchVariables.length)
        .append(", ")
        .append(Arrays.asList(searchVariables));
    s.append(", [");
    appendSearchSeqItems(s);
    s.append("]");
    s.append(", ").append(varSelectionHeuristic).append(", ").append(explore).append(")");
    s.append(")");
  }

  private void appendSeqSearchToString(StringBuilder s) {
    s.append("seq_search([");
    appendSearchSeqItems(s);
    s.append("])");
  }

  private void appendSearchSeqItems(StringBuilder s) {
    for (int i = 0; i < searchSeq.size(); i++) {
      if (i == searchSeq.size() - 1) {
        s.append(searchSeq.get(i));
      } else {
        s.append(searchSeq.get(i)).append(", ");
      }
    }
  }

  /** Pair of comparator variables for tie-breaking. */
  public static class ComparatorsVar<T extends Var> {
    final ComparatorVariable<T> v1;
    final ComparatorVariable<T> v2;

    /**
     * Creates a pair of variable comparators for variable selection and tie-breaking.
     *
     * @param v1 the primary variable comparator
     * @param v2 the tie-breaking variable comparator
     */
    public ComparatorsVar(ComparatorVariable<T> v1, ComparatorVariable<T> v2) {
      this.v1 = v1;
      this.v2 = v2;
    }

    /**
     * Creates a variable comparator with only a primary comparator.
     *
     * @param v1 the primary variable comparator
     */
    public ComparatorsVar(ComparatorVariable<T> v1) {
      this.v1 = v1;
      this.v2 = null;
    }

    /**
     * Returns the primary variable selector.
     *
     * @return the primary variable comparator
     */
    public ComparatorVariable<T> getVarSel() {
      return v1;
    }

    /**
     * Returns the tie-breaking variable selector.
     *
     * @return the tie-breaking variable comparator
     */
    public ComparatorVariable<T> getTieSel() {
      return v2;
    }

    /** {@inheritDoc} */
    @Override
    public String toString() {
      return "(" + v1 + ", " + v2 + ")";
    }
  }
}
