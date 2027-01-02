/*
 * Tables.java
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

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BooleanSupplier;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Routes;
import org.jacop.constraints.TableCliques;
import org.jacop.constraints.lp.TimeIndexedBound;
import org.jacop.core.AffineView;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.ExpPeqR;
import org.jacop.floats.constraints.LinearFloatRelaxation;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PgteqC;
import org.jacop.floats.constraints.PltC;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.constraints.PmulCeqR;
import org.jacop.floats.constraints.PmulQeqR;
import org.jacop.floats.constraints.PneqC;
import org.jacop.floats.constraints.PplusCeqR;
import org.jacop.floats.constraints.PplusQeqR;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.constraints.ClampedBounds;
import org.jacop.fz.constraints.IndexDisjunctionDetector;
import org.jacop.fz.constraints.SaturatedProducts;
import org.jacop.fz.constraints.TableVariableElimination;
import org.jacop.fz.constraints.ZeroSumDetector;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.LinearForm;
import org.jacop.set.constraints.SetMirror;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetVar;

/**
 * This class contains information about all variables, including the variables which are used by
 * search.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class Tables {

  public final Map<IntVar, IntVar> aliasTable = new LinkedHashMap<>();

  // aliasTable by the store index of the key, for getAlias, whose lookups of aliasTable missed the
  // cache on large models (a sixth of the set-up of MaxSAT 2021 relational-inference ar-2); the
  // key is kept too, since a variable of another store may have the same index, and two keys with
  // one index (of two stores) leave getAlias to aliasTable
  private IntVar[] aliasKeys = new IntVar[0];

  private IntVar[] aliasValues = new IntVar[0];

  private boolean sharedAliasIndex;

  // the variables given an alias, in the order of putAlias, from which getVariableArray learns the
  // elements of an array to resolve since its last call: it resolved the whole array at each access
  // of one element, so that n constraints over the elements y[i] of an array of n variables took 22
  // s to load at n = 10,000, and more than 120 s when bool2int made aliases between the accesses
  private final List<IntVar> aliasLog = new ArrayList<>();

  // what getVariableArray knows of the aliases in each array of variables it resolved
  private final Map<IntVar[], ArrayAliases> arrayAliases = new IdentityHashMap<>();

  /**
   * The state of the aliases in an array of variables after its last resolution by
   * getVariableArray: every element but those at the positions of unstable is its own alias, as
   * long as no variable after position synced of the alias log is an element of the array.
   */
  private static final class ArrayAliases {

    // the size of the alias log at the last resolution
    int synced;

    // the positions of the elements that have an alias (an alias of an alias)
    int[] unstable;

    // the positions of each element of the array, built when first needed; a position may be
    // listed under a variable that is no longer there
    Map<IntVar, int[]> positions;

    void addPosition(IntVar x, int p) {
      int[] list = positions.get(x);
      if (list == null) {
        list = new int[2];
      } else if (list[0] + 1 == list.length) {
        list = Arrays.copyOf(list, 2 * list.length);
      }
      list[++list[0]] = p;
      positions.put(x, list);
    }
  }

  // the arrays of parameters whose entries all lie within JaCoP's integer range
  private final Set<int[]> constantsInRange = Collections.newSetFromMap(new IdentityHashMap<>());

  /** Under --proof, the trail of the root propagation, which the proof derives; null otherwise. */
  AtomicTrail rootTrail;

  /** Whether --proof wrote the proof that the root propagation fails. */
  boolean rootFailureProved;

  /**
   * Under --proof, the sets of the constraints, found before any constraint was translated and
   * mirrored then unless already fixed: the proof states them as declared.
   */
  final Set<SetVar> setsStatedAsDeclared = Collections.newSetFromMap(new IdentityHashMap<>());

  /** Under --proof, why the sets were not mirrored before the translation, or null. */
  String setsNotMirrored;

  /** Whether a set made while the constraints are translated is mirrored before its first one. */
  boolean mirrorsSetsBeforeConstraints;

  /** The open elements of the sets mirrored so far before their first constraint. */
  long mirroredElements;

  /**
   * Under --proof, mirrors each set of a constraint about to be posted that has no constraint yet,
   * such as one a decomposition made, as the sets of the model were before the translation: its
   * domain as made, which the constraints that define it imply, becomes the domain the proof
   * states, and each later change has a reason. A set with a constraint but no mirror is left to
   * {@link #setsNotStatedAsDeclared}, and so are all once the sets have too many elements to
   * mirror.
   *
   * @param store the store of the model
   * @param c the constraint about to be posted
   */
  public void mirrorNewSetsOf(Store store, Constraint c) {
    if (!mirrorsSetsBeforeConstraints || setsNotMirrored != null) {
      return;
    }
    for (Var v : c.arguments()) {
      if (v instanceof SetVar s
          && !s.singleton()
          && s.lcgMirror() == null
          && s.sizeConstraints() == 0) {
        mirroredElements += (long) s.domain.lub().getSize() - s.domain.glb().getSize();
        if (mirroredElements > Solve.MAX_MIRRORED_ELEMENTS) {
          setsNotMirrored =
              "the sets have more than " + Solve.MAX_MIRRORED_ELEMENTS + " open elements to mirror";
          return;
        }
        SetMirror mirror = new SetMirror(s);
        store.impose(mirror);
        setsStatedAsDeclared.add(s);
        stateAsMade(mirror);
      }
    }
  }

  // the root trail states a variable it first sees at a change with its domain after that change:
  // seen now, the variables of a mirror made after the trail was attached are stated as made, and
  // each change by the constraints posted next has a reason
  private void stateAsMade(SetMirror mirror) {
    if (rootTrail != null) {
      for (IntVar x : mirror.mirrorVariables()) {
        rootTrail.rootDomain(x);
      }
    }
  }

  /**
   * Under --proof, why the proof cannot state the sets of the model as declared: they were not
   * mirrored before the translation, or a set that was not has a constraint now, so that its domain
   * may have changed without a reason. A mirror made now would state the set as the propagation
   * left it, and a proof over it may hold its contradiction in the model.
   *
   * @param store the store of the model
   * @return the reason, or null if the proof states every set with a constraint as declared
   */
  String setsNotStatedAsDeclared(Store store) {
    if (setsNotMirrored != null) {
      return setsNotMirrored;
    }
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] instanceof SetVar s
          && !s.singleton()
          && !setsStatedAsDeclared.contains(s)
          && s.sizeConstraints() > (s.lcgMirror() == null ? 0 : 1)) {
        return "set " + s.id() + " was constrained without being mirrored first";
      }
    }
    return null;
  }

  // a constraint whose constant arguments alone admit no solution, whatever the domains
  private boolean unsatisfiableByArguments;

  /**
   * Records that the constant arguments of a constraint admit no solution whatever the domains of
   * its variables are, so that the failure it raises proves unsatisfiability even when a domain was
   * narrowed to JaCoP's integer range.
   */
  public void unsatisfiableByArguments() {
    unsatisfiableByArguments = true;
  }

  /** The Boolean variables that integer variables are aliases of (the values of aliasTable). */
  private final Set<IntVar> aliasTargets = new HashSet<>();

  final HashMap<Integer, IntVar> constantTable = new HashMap<>();
  final HashMap<Integer, BooleanVar> constantTableBoolean = new HashMap<>();
  final HashMap<Double, FloatVar> constantFloatTable = new HashMap<>();
  // intTable keeps both int & bool (0=false, 1=true) parameters
  final HashMap<String, Integer> intTable = new LinkedHashMap<>();
  final HashMap<String, Double> floatTable = new LinkedHashMap<>();
  final HashMap<String, int[]> intArrayTable =
      new HashMap<>(); // boolean are also stored here as 0/1 values
  // arrays of parameters read as arrays of constants while the constraints are posted: each
  // detector that looked at an element read the array again, boxing every entry (2000 elements
  // over one array of 20,000 integers: 5 GB of Integer allocated by six detectors)
  private final HashMap<String, IntVar[]> constantArrayTable = new LinkedHashMap<>();
  final HashMap<String, double[]> floatArrayTable = new LinkedHashMap<>();
  final HashMap<String, IntDomain> setTable = new LinkedHashMap<>();
  final HashMap<String, IntDomain[]> setArrayTable = new LinkedHashMap<>();
  final HashMap<String, IntVar> variableTable = new LinkedHashMap<>();
  final HashMap<String, IntVar[]> variableArrayTable = new LinkedHashMap<>();
  final HashMap<String, FloatVar> variableFloatTable = new LinkedHashMap<>();
  final HashMap<String, FloatVar[]> variableFloatArrayTable = new LinkedHashMap<>();
  final HashMap<String, SetVar> setVariableTable = new LinkedHashMap<>();
  final HashMap<String, SetVar[]> setVariableArrayTable = new LinkedHashMap<>();
  final ArrayList<Var> outputVariables = new ArrayList<>();
  final ArrayList<OutputArrayAnnotation> outputArray = new ArrayList<>();
  final ArrayList<Var> defaultSearchVariables = new ArrayList<>();

  // variables the search labels before any other (the lattice variables of a reformulation)
  final ArrayList<Var> searchFirst = new ArrayList<>();
  final ArrayList<Var> defaultSearchFloatVariables = new ArrayList<>();
  final ArrayList<Var[]> defaultSearchArrays = new ArrayList<>();
  final ArrayList<Var[]> defaultSearchFloatArrays = new ArrayList<>();
  final ArrayList<Var> defaultSearchSetVariables = new ArrayList<>();
  final ArrayList<Var[]> defaultSearchSetArrays = new ArrayList<>();
  // variables named by a defines_var annotation of a constraint
  final ArrayList<Var> definedVariables = new ArrayList<>();
  // with -a or -n N, the other variables of the constraint that defines each variable of
  // definedVariables that is not half-reified, whose values fix it (null otherwise)
  Map<Var, Var[]> definitions;
  // the variables of definedVariables named by a half-reified constraint (b -> c, MiniZinc *_imp),
  // which bounds b but does not fix it from the other variables
  final ArrayList<Var> halfDefinedVariables = new ArrayList<>();
  // the variables of definedVariables that are value literals b <-> x = c or b <-> x != c, which
  // free search branches on with the variables of the first part (see definedLastVariables)
  final ArrayList<Var> valueLiterals = new ArrayList<>();
  // the variable x of each value literal, at the same position as the literal in valueLiterals
  final ArrayList<Var> valueLiteralVariables = new ArrayList<>();
  // org.jacop.fz.valueLiteralsFirst=false puts the value literals with the other defined variables
  static final boolean VALUE_LITERALS_FIRST =
      !"false".equals(System.getProperty("org.jacop.fz.valueLiteralsFirst"));
  // whether the solve item carries a search annotation; set before the constraints are posted
  boolean searchAnnotated;

  // float variables declared var_is_introduced or is_defined_var: MiniZinc's intermediate results
  final ArrayList<Var> introducedFloatVariables = new ArrayList<>();

  // float variables that the constraint of their defines_var annotation computes from the others
  // (the result of float_times, float_plus, ..., or a term of float_lin_eq with a coefficient)
  final ArrayList<Var> functionalFloatVariables = new ArrayList<>();

  // the float variables each functionalFloatVariables entry is computed from
  final Map<Var, Var[]> functionalFloatArguments = new IdentityHashMap<>();

  // float variables declared without bounds (var float), whose domain JaCoP caps at its float range
  final ArrayList<FloatVar> unboundedFloatVariables = new ArrayList<>();

  // variables that no constraint uses any more, such as the sums merged into a minimum
  final ArrayList<Var> unusedVariables = new ArrayList<>();

  // the unused variables that symmetry breaking constrained since (it works on the parsed model):
  // LCG needs literals for them, while the readers of unusedVariables that compare the store with
  // the parsed model (the CNF, the objective presolve, the printed values) still treat them as
  // dropped
  final ArrayList<Var> symmetryConstrained = new ArrayList<>();

  /** The variables that table variable elimination joined out of the model, or null. */
  TableVariableElimination tableElimination;

  // in a copy made by mapTo: the copies of the variables table variable elimination joined out of
  // the model (tableElimination itself stays with the loaded store, whose values it prints)
  Set<Var> eliminatedCopies;

  /**
   * The variables of this store that table variable elimination joined out of the model: their
   * values are computed when a solution is printed, so they are not searched.
   */
  Set<Var> eliminatedVariables() {
    if (tableElimination != null) {
      return tableElimination.eliminated();
    }
    return eliminatedCopies == null ? Set.of() : eliminatedCopies;
  }

  // the output variables whose defining sums ZeroSumDetector dropped, null if none
  ZeroSumDetector.OutputSums zeroSums;

  // the index variables and results that IndexDisjunctionDetector left out, null if none
  IndexDisjunctionDetector.Values indexDisjunctions;

  // the cost function network of the objective (-Dorg.jacop.fz.costNetwork=true), until Solve
  // builds
  // its bound
  org.jacop.fz.constraints.CostNetworkDetector costNetwork;

  // a satisfaction model over small domains compiled into one CNF, which Solve gives to JaSAT
  public org.jacop.fz.constraints.ClausalModel clausalModel;

  // the variables a detector left without constraints in the store while the constraint items it
  // replaced, which the CNF encodes, still define them, and which it does not list in
  // unusedVariables: the Boolean c of a copy that PartialCopyDetector merged
  final Set<IntVar> clausalFreed = Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * The constraints of the sequences that the sequence detector posts over windows that stay
   * posted: each is equivalent to its windows, so a model of clauses leaves them out.
   */
  public final Set<Constraint> windowSequences = Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * The lex-leader constraints of symmetry breaking, each as the pairs {x, y} of vectors it orders
   * by x lexicographically at most y, so that a model of clauses can give them to JaSAT as clauses.
   */
  public final Map<Constraint, List<IntVar[][]>> lexPairs = new IdentityHashMap<>();

  // variables the detectors add for redundant constraints, which follow from the model's own: the
  // search of lazy clause generation branches on them last
  final ArrayList<Var> auxiliaryVariables = new ArrayList<>();

  // the block sums of linear constraints split for lazy clause generation
  final ArrayList<IntVar> splitSums = new ArrayList<>();

  // the block counts of long counts split for lazy clause generation
  final ArrayList<IntVar> splitCounts = new ArrayList<>();

  // whether the linear rows of the model were set rows before linear overlap factoring rewrote
  // them (LinearOverlapDetector.setRows), and the integer variables they define
  boolean overlapSetRows;

  final ArrayList<IntVar> overlapSetRowsDefined = new ArrayList<>();

  // the rows that linear overlap factoring reduced to a multiple of one sub-sum, k * z rel c:
  // posted as bounds of z, they reach the linear relaxation only from here
  final ArrayList<LinearForm> overlapUnitRows = new ArrayList<>();

  // the tables of the model, for the clique rows of the linear relaxation
  private final ArrayList<TableCliques.Table> tables = new ArrayList<>();

  // vehicle routes found in the model and not imposed, for the route neighbourhoods of LNS
  private final ArrayList<Routes> lnsRoutes = new ArrayList<>();

  private final ArrayList<IntVar[]> lnsSuccessors = new ArrayList<>();
  // IntVar zero, one;
  Store store;
  int numberBoolVariables;
  int numberFloatVariables;
  int numberSetVariables;
  // MiniZinc on_restart built-ins of the model, or null
  OnRestart onRestart;

  /**
   * The tiling by arithmetic progressions found in the model ({@link
   * org.jacop.fz.constraints.ProgressionTilingDetector}), whose branching satisfaction search
   * without an annotation uses, or null.
   */
  public org.jacop.fz.constraints.ProgressionTilingDetector.Tiling progressionTiling;

  /**
   * The positions of the values of the Hamiltonian paths written as a numbering ({@link
   * org.jacop.fz.constraints.NumberedPathDetector}): positions[k] is the cell (1-based) of value k
   * + 1. The satisfaction search of a model without an annotation follows the path over them.
   */
  public final List<IntVar[]> pathPositions = new ArrayList<>();

  /**
   * The bound of a model of maximum clique and nothing else ({@link
   * org.jacop.fz.constraints.MaxCliqueDetector}), whose search without an annotation branches on
   * its vertices, or null.
   */
  public org.jacop.constraints.MaxCliqueBound maxClique;

  // the domains of the variables of inverse channels as declared, before the constraints prune
  // them, for ConditionalValueSwaps
  private final Map<IntVar, IntDomain> channelDomains = new IdentityHashMap<>();

  /**
   * Records the domain of a variable of an inverse channel before the constraints of the model
   * prune it.
   *
   * @param v the variable
   */
  public void recordChannelDomain(IntVar v) {
    channelDomains.computeIfAbsent(v, x -> x.dom().cloneLight());
  }

  /**
   * The domain of a variable of an inverse channel as declared.
   *
   * @param v the variable
   * @return its domain before the constraints were posted, or its current domain if it was not
   *     recorded
   */
  IntDomain channelDomain(IntVar v) {
    IntDomain d = channelDomains.get(v);
    return d != null ? d : v.dom();
  }

  // the variables defined as functions of bin loads, for the arc-flow blocks of the time-indexed
  // bound (org.jacop.lp.arcFlow)
  List<TimeIndexedBound.LoadFunction> loadFunctions = List.of();
  // variables whose declared domain reached beyond JaCoP's integer range and was narrowed to it
  private final ArrayList<ClampedDomain> clampedDomains = new ArrayList<>();

  /**
   * A variable whose declared domain was narrowed to JaCoP's integer range.
   *
   * @param ident the variable's identifier
   * @param declared the declared bounds, as written in the model
   * @param low whether the lower bound was raised
   * @param high whether the upper bound was lowered
   * @param unbounded whether the variable was declared without bounds (var int)
   * @param list whether the domain was declared as a list, which keeps only its values within the
   *     range and holds no value between them and the declared bounds
   */
  record ClampedDomain(
      String ident, String declared, boolean low, boolean high, boolean unbounded, boolean list) {}

  /**
   * It constructs the storage object to store different objects, like int, array of ints, sets, ...
   * .
   */
  public Tables() {}

  /**
   * Constructs the storage object with a store reference.
   *
   * @param s the constraint store
   */
  public Tables(Store s) {
    this.store = s;
  }

  void noteClampedDomain(ClampedDomain d) {
    clampedDomains.add(d);
  }

  /**
   * Notes that a declared float domain reached beyond JaCoP's float range and was narrowed to it:
   * the values cut off may hold every solution, or the better ones.
   */
  void noteNarrowedFloatDomain() {
    floatDomainsNarrowed = true;
  }

  /**
   * Notes a constraint some of whose solutions JaCoP's float intervals cannot tell apart from
   * non-solutions: a completed search then proves neither unsatisfiability nor optimality, as for a
   * narrowed float domain.
   */
  public boolean noteInexactFloatConstraint() {
    floatDomainsNarrowed = true;
    boolean first = !inexactFloatConstraint;
    inexactFloatConstraint = true;
    return first;
  }

  private boolean inexactFloatConstraint;

  // the exponents p and results q of the constraints exp(p) = q (float_exp, float_ln, float_log10,
  // float_log2, float_pow), at the same positions
  private final List<FloatVar> expArguments = new ArrayList<>();
  private final List<FloatVar> expResults = new ArrayList<>();

  // exp(p) for p below it is subnormal, and 0 below -745: those p are no longer told apart
  private static final double EXP_UNDERFLOW = Math.log(Double.MIN_NORMAL);

  /** Notes a constraint exp(p) = q, which is checked in every solution. */
  public void noteExp(FloatVar p, FloatVar q) {
    expArguments.add(p);
    expResults.add(q);
  }

  /**
   * Tells whether, in the current solution, the exponent of an exp constraint reaches where exp
   * underflows (below ln of the least normal double) while its result is read back: exp(p) is then
   * the box [0, 4.9e-324] for every p below -745, whose inverse is every p below -744.4, so a
   * constraint that takes the logarithm of the result, divides by it or ties it to another exp may
   * hold in no real solution (r = ln(exp(p)) minimised gave r = -1e100 for p in -1000..-800, and
   * exp(-800) / exp(-801) gave 0.99999). The solution may then be none. A result compared only with
   * constants, or the objective, is exact within the float precision and does not count.
   */
  public boolean expUnderflowInSolution() {
    for (int i = 0; i < expArguments.size(); i++) {
      FloatVar p = expArguments.get(i);
      FloatVar q = expResults.get(i);
      if (p.min() < EXP_UNDERFLOW && readBack(p, q)) {
        return true;
      }
    }
    return false;
  }

  // the factor up to which scalings pass the result of an exp on: its error of at most 5e-324
  // stays below 1e-100, far within the float precision
  private static final double SCALE_LIMIT = 1e200;

  // the variables that were singletons when a product with them was posed: constant factors
  private final Set<FloatVar> constantFactors = Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * Notes the factors of a product posed now that are constants (singletons when it is posed); at a
   * solution every float variable is a singleton.
   */
  public void noteProduct(FloatVar x, FloatVar y) {
    if (x.singleton()) {
      constantFactors.add(x);
    }
    if (y.singleton()) {
      constantFactors.add(y);
    }
  }

  // whether q, the result of exp(p) = q, is read back: it is in a constraint other than that exp,
  // the comparisons of q with a constant and an exp of q (exp(q) is 1 within an ulp), and the
  // equalities, sums and scalings of q by a constant, whose other variables are followed in the
  // same way with the factor by which they scale q, held at 1 at least (a scaling down and back up
  // keeps the error of the box scaled up): a comparison of 1e100 q with 1e-230 bounds q by 1e-330,
  // so a comparison counts only at a factor up to 1. A variable reached again with a larger
  // factor is on a cycle that scales q up, which counts too, so every variable is looked at once. A
  // worklist, not a recursion: a
  // chain of thousands of sums. Every constraint ever attached to a variable is looked at, the
  // removed ones too
  private boolean readBack(FloatVar p, FloatVar q) {
    // the largest factor with which each variable was reached
    Map<FloatVar, Double> reached = new IdentityHashMap<>();
    // the variables to look at, each with the constraint it was reached through (none for q)
    List<FloatVar> vars = new ArrayList<>();
    List<Constraint> vias = new ArrayList<>();
    reached.put(q, 1.0);
    vars.add(q);
    vias.add(null);
    List<FloatVar> next = new ArrayList<>();
    List<Double> nextScales = new ArrayList<>();
    while (!vars.isEmpty()) {
      FloatVar v = vars.removeLast();
      Constraint via = vias.removeLast();
      double scale = reached.get(v);
      if (scale > 1 && boundNearZero(v, scale)) {
        return true;
      }
      if (v.dom().modelConstraints == null) {
        continue;
      }
      for (Constraint[] event : v.dom().modelConstraints) {
        if (event == null) {
          continue;
        }
        for (Constraint c : event) {
          if (c == null || c == via) {
            continue;
          }
          next.clear();
          nextScales.clear();
          if (readsBack(c, v, p, scale, next, nextScales)) {
            return true;
          }
          for (int i = 0; i < next.size(); i++) {
            FloatVar w = next.get(i);
            double ws = nextScales.get(i);
            if (ws > SCALE_LIMIT) {
              return true;
            }
            Double before = reached.get(w);
            if (before == null) {
              reached.put(w, ws);
              vars.add(w);
              vias.add(c);
            } else if (ws > before) {
              // a cycle that scales the result up: each round may scale it further
              return true;
            }
          }
        }
      }
    }
    return false;
  }

  // whether v, the result of an exp scaled by the given factor, has a bound at the root that keeps
  // it away from 0 by less than the factor times the least normal double: a declared bound, or a
  // comparison with an exact constant that was narrowed into the domain and posted no constraint
  // (2^200 q >= 2^-880). A bound on the side of 0 is not seen: propagation at the root has already
  // narrowed v into the scaled box of the underflow
  private static boolean boundNearZero(FloatVar v, double scale) {
    FloatDomain root = v.dom();
    while (root.previousDomain() != null) {
      root = root.previousDomain();
    }
    double limit = scale * Double.MIN_NORMAL;
    return root.min() > 0 && root.min() < limit || root.max() < 0 && root.max() > -limit;
  }

  // whether c reads back v, which is the result of the exp scaled by the given factor; the
  // variables to which it passes v on go to next, with their factors
  private boolean readsBack(
      Constraint c,
      FloatVar v,
      FloatVar p,
      double scale,
      List<FloatVar> next,
      List<Double> scales) {
    if (c instanceof ExpPeqR exp) {
      // the exp of the result is no reading back, another exp with the same result is
      return exp.q == v && exp.p != p;
    }
    if (c instanceof LinearFloatRelaxation) {
      // redundant with the rows of the model, which are looked at themselves: a redundant
      // constraint only prunes more and never lets a solution through
      return false;
    }
    if (c instanceof PeqC
        || c instanceof PneqC
        || c instanceof PltC
        || c instanceof PlteqC
        || c instanceof PgtC
        || c instanceof PgteqC) {
      return scale > 1;
    }
    if (c instanceof PplusQeqR sum && sum.p == sum.q) {
      // v + v = r doubles v, and r = 2 w halves it (held at 1 at least)
      if (sum.p == v && sum.r != v) {
        next.add(sum.r);
        scales.add(scale * 2);
        return false;
      }
      if (sum.r == v && sum.p != v) {
        next.add(sum.p);
        scales.add(scale);
        return false;
      }
      return true;
    }
    if (c instanceof PeqQ || c instanceof PplusQeqR || c instanceof PplusCeqR) {
      // the error of v, at most 5e-324 times the factor, passes on unscaled to the others
      for (Var w : c.arguments()) {
        if (w != v) {
          next.add((FloatVar) w);
          scales.add(scale);
        }
      }
      return false;
    }
    if (c instanceof PmulCeqR m) {
      double k = Math.abs(m.c);
      if (m.p == v && m.r != v) {
        next.add(m.r);
        scales.add(Math.max(1, scale * k));
        return false;
      }
      if (m.r == v && m.p != v && k > 0) {
        next.add(m.p);
        scales.add(Math.max(1, scale / k));
        return false;
      }
      return true;
    }
    if (c instanceof PmulQeqR m && m.p != m.q) {
      // a product with a constant (a decimal constant is an interval of two doubles)
      FloatVar factor = m.p == v ? m.q : m.q == v ? m.p : null;
      if (factor != null
          && m.r != v
          && constantFactors.contains(factor)
          && (factor.min() > 0 || factor.max() < 0)) {
        next.add(m.r);
        scales.add(Math.max(1, scale * Math.max(Math.abs(factor.min()), Math.abs(factor.max()))));
        return false;
      }
    }
    return true;
  }

  /**
   * Tells whether a declared float domain was narrowed to JaCoP's float range. A completed search
   * then proves neither unsatisfiability nor optimality.
   *
   * @return true if a declared float domain was narrowed.
   */
  public boolean floatDomainsNarrowed() {
    for (int i = 0; !floatDomainsNarrowed && i < inexactFloatChecks.size(); i++) {
      floatDomainsNarrowed = inexactFloatChecks.get(i).getAsBoolean();
    }
    return floatDomainsNarrowed;
  }

  /**
   * Notes a check made when a completed search would claim unsatisfiability or optimality: when it
   * holds, a float constraint was inexact, as for {@link #noteInexactFloatConstraint()}, which the
   * check may call itself.
   *
   * @param check tells whether a float constraint turned out inexact.
   */
  public void noteInexactFloatCheck(BooleanSupplier check) {
    inexactFloatChecks.add(check);
  }

  private final List<BooleanSupplier> inexactFloatChecks = new ArrayList<>();

  private boolean floatDomainsNarrowed;

  /**
   * Notes a float variable declared without bounds (var float), created over JaCoP's float range:
   * without a value, or equal to such a variable, its values beyond the range are cut off.
   *
   * @param v the variable
   */
  void addCappedFloat(FloatVar v) {
    cappedFloats.add(v);
  }

  /**
   * Tells whether a float variable was noted by {@link #addCappedFloat(FloatVar)}.
   *
   * @param v the variable
   * @return true if its domain is the float range for want of declared bounds.
   */
  boolean isCappedFloat(FloatVar v) {
    return cappedFloats.contains(v);
  }

  /**
   * Notes the constraint of the model if it names a float variable declared without bounds: the
   * range of the variable then may cut off every solution. int2float does not count, since an
   * integer lies within the float range; a variable that no constraint names does not either.
   *
   * @param constraint a constraint of the model, as read
   */
  void noteCappedFloatUses(ASTConstElem constraint) {
    if (floatWithoutBounds || cappedFloats.isEmpty() || "int2float".equals(constraint.getName())) {
      return;
    }
    floatWithoutBounds = namesCappedFloat(constraint);
  }

  /**
   * Leaves untracked the floats declared without bounds that the functional constraints of the
   * model define from arguments of bounded values ({@link FloatImageBounds}): f = int2float(x) is
   * an integer of JaCoP's integer range, sin(f) lies within [-1, 1], whatever other constraints
   * name them. Called before {@link #noteCappedFloatUses(ASTConstElem)}.
   *
   * @param constraints the constraints of the model, as read
   */
  void untrackBoundedImages(List<ASTConstElem> constraints) {
    if (!cappedFloats.isEmpty()) {
      cappedFloats.removeAll(FloatImageBounds.bounded(this, cappedFloats, constraints));
    }
  }

  private boolean namesCappedFloat(Node node) {
    if (node instanceof ASTScalarFlatExpr e && (e.getType() == 2 || e.getType() == 3)) {
      FloatVar[] array = variableFloatArrayTable.get(e.getIdent());
      if (array != null) {
        for (int i = 0; i < array.length; i++) {
          if ((e.getType() == 2 || e.getInt() == i) && cappedFloats.contains(array[i])) {
            return true;
          }
        }
      } else if (cappedFloats.contains(variableFloatTable.get(e.getIdent()))) {
        return true;
      }
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      if (namesCappedFloat(node.jjtGetChild(i))) {
        return true;
      }
    }
    return false;
  }

  private final Set<FloatVar> cappedFloats = Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * Notes a declared float variable that its declaration fixes (a value, or equal bounds), before
   * any constraint: a constant of the model, which a row may take as one.
   *
   * @param v the variable
   */
  void noteFloatFixedByDeclaration(FloatVar v) {
    fixedByDeclaration.add(v);
  }

  private final Set<FloatVar> fixedByDeclaration =
      Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * Tells whether a constraint of the model names a float variable declared without bounds. A
   * failure, while the model is read or by a completed search, then proves no unsatisfiability.
   *
   * @return true if such a float variable is constrained.
   */
  public boolean floatWithoutBounds() {
    return floatWithoutBounds;
  }

  private boolean floatWithoutBounds;

  /**
   * Tells whether a declared float variable, not a constant of the model, holds a single value. A
   * linear row built while it held it took that value as a constant of the row, which may come from
   * the end of JaCoP's float range (g = 1e140 f + 1e150 with g capped at 1e150 fixes f = 0).
   *
   * @return true if a declared float variable is fixed.
   */
  public boolean declaredFloatFixed() {
    Set<FloatVar> constants = Collections.newSetFromMap(new IdentityHashMap<>());
    constants.addAll(constantFloatTable.values());
    constants.addAll(fixedByDeclaration);
    for (FloatVar v : variableFloatTable.values()) {
      if (v.min() == v.max() && !constants.contains(v)) {
        return true;
      }
    }
    for (FloatVar[] a : variableFloatArrayTable.values()) {
      for (FloatVar v : a) {
        if (v != null && v.min() == v.max() && !constants.contains(v)) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Notes that a set variable was declared over elements beyond JaCoP's integer range and created
   * over the elements within it: the rows of the model, which show the narrowing of integer
   * variables harmless, say nothing about the elements of sets cut off.
   */
  void noteNarrowedSetDomain() {
    setDomainsNarrowed = true;
  }

  // a set variable lost the elements of its declared domain beyond JaCoP's integer range
  private boolean setDomainsNarrowed;

  // a constant beyond JaCoP's integer range was given to a constraint where a variable is expected
  private boolean constantBeyondRange;

  // a value beyond JaCoP's integer range was given as the initial value of a variable whose
  // declared domain holds it
  private boolean initialValueBeyondRange;

  // above 0 while a constraint of the model is translated
  private int generatingConstraint;

  // the arrays of variables whose value holds a constant beyond JaCoP's integer range
  private final Set<String> arraysBeyondRange = new HashSet<>();

  // a constraint of the model was given a variable fixed beyond JaCoP's integer range, as an
  // element of the value of an array of variables ([600000000, x]): most translations expect the
  // domains of their variables within the range, so a failure proves no unsatisfiability
  private boolean variableBeyondRangeGiven;

  /**
   * Notes a variable given to a constraint of the model as it is translated, when it is fixed
   * beyond JaCoP's integer range.
   *
   * @param v the variable
   */
  public void checkModelVariable(IntVar v) {
    if (generatingConstraint > 0
        && !variableBeyondRangeGiven
        && (v.min() < IntDomain.MIN_INT || v.max() > IntDomain.MAX_INT)) {
      variableBeyondRangeGiven = true;
    }
  }

  /**
   * Tells whether the model gives a constraint a constant beyond JaCoP's integer range where a
   * variable is expected, or a variable an initial value beyond it. A failure then proves no
   * unsatisfiability.
   *
   * @return true if such a constant was met.
   */
  public boolean constantBeyondRange() {
    return constantBeyondRange || initialValueBeyondRange;
  }

  /**
   * Notes an initial value beyond JaCoP's integer range given to a variable whose declared domain
   * holds it: the declaration fails because of the range, which proves no unsatisfiability.
   */
  void noteInitialValueBeyondRange() {
    initialValueBeyondRange = true;
  }

  /**
   * Marks the translation of a constraint of the model, during which getModelConstant notes a
   * constant beyond JaCoP's integer range.
   *
   * @param generating true when the translation begins, false when it ends
   */
  void generatingConstraint(boolean generating) {
    generatingConstraint += generating ? 1 : -1;
  }

  /**
   * Notes a variable declared without bounds (var int), created over JaCoP's integer range: its
   * values beyond the range are cut off as for a narrowed declared domain.
   *
   * @param ident the identifier of the variable or of the array of variables
   */
  void noteUnboundedDomain(String ident) {
    clampedDomains.add(new ClampedDomain(ident, "int", true, true, true, false));
  }

  // the unbounded declarations equal to a variable (var int: a = y), by identifier: {a, y}
  private final Map<String, IntVar[]> unboundedEqualTo = new HashMap<>();

  /**
   * Notes that an unbounded declaration (var int: a = y), noted by {@link #noteUnboundedDomain},
   * makes its variable equal to another variable.
   *
   * @param ident the identifier of the declared variable
   * @param a the declared variable
   * @param y the variable it is declared equal to
   */
  void noteUnboundedEqualTo(String ident, IntVar a, IntVar y) {
    unboundedEqualTo.put(ident, new IntVar[] {a, y});
  }

  // whether every narrowed domain is that of an unbounded declaration equal to a variable whose
  // domain was not narrowed (var int: a = y, y declared over values in JaCoP's range): a takes
  // only y's values in every solution of the model as declared, so the narrowing cuts off none
  private boolean onlyBoundedAliasesNarrowed() {
    Set<IntVar> narrowed = Collections.newSetFromMap(new IdentityHashMap<>());
    for (ClampedDomain d : clampedDomains) {
      if (exactClampedArrays.contains(d.ident())) {
        continue;
      }
      IntVar[] pair = unboundedEqualTo.get(d.ident());
      if (!d.unbounded() || pair == null) {
        return false;
      }
      narrowed.add(pair[0]);
    }
    for (ClampedDomain d : clampedDomains) {
      if (!exactClampedArrays.contains(d.ident())
          && narrowed.contains(unboundedEqualTo.get(d.ident())[1])) {
        return false;
      }
    }
    return true;
  }

  // the initialised arrays of variables whose declared element domain was narrowed: the domain is
  // imposed on the elements of the value as declared, so its narrowing cuts off no value
  private final Set<String> exactClampedArrays = new HashSet<>();

  /**
   * Notes that the narrowed element domain of an initialised array of variables is imposed on its
   * elements as declared, so that the narrowing cuts off no value of the model.
   *
   * @param ident the identifier of the array
   */
  void noteExactClampedArray(String ident) {
    exactClampedArrays.add(ident);
  }

  // whether a narrowed declared domain may have cut off a value of the model
  private boolean narrowingCutValues() {
    for (ClampedDomain d : clampedDomains) {
      if (!exactClampedArrays.contains(d.ident())) {
        return true;
      }
    }
    return false;
  }

  // pairs of variables a declaration makes equal (var int: x = y), with the bounds each had
  // before the equality was imposed
  private final List<IntVar[]> declaredEqualities = new ArrayList<>();
  private final Set<IntVar> declaredEqual = Collections.newSetFromMap(new IdentityHashMap<>());
  private final IdentityHashMap<IntVar, long[]> boundsBeforeEquality = new IdentityHashMap<>();
  private final Set<SetVar> declaredEqualSets = Collections.newSetFromMap(new IdentityHashMap<>());
  // the factor the objective was divided by (ObjectiveScaling), and the identifiers of the
  // variables that hold the divided values
  private long objectiveScale = 1;
  private final Set<String> scaledIdents = new HashSet<>();

  /**
   * Notes that the declaration of a variable makes it equal to another, before the equality is
   * imposed.
   *
   * @param x the declared variable
   * @param y the variable it is declared equal to
   */
  void noteDeclaredEquality(IntVar x, IntVar y) {
    declaredEqualities.add(new IntVar[] {x, y});
    declaredEqual.add(x);
    declaredEqual.add(y);
    boundsBeforeEquality.putIfAbsent(x, new long[] {x.min(), x.max()});
    boundsBeforeEquality.putIfAbsent(y, new long[] {y.min(), y.max()});
  }

  /**
   * The pairs of variables declarations make equal.
   *
   * @return the pairs
   */
  public List<IntVar[]> declaredEqualities() {
    return declaredEqualities;
  }

  /**
   * Whether a declaration makes the variable equal to another one. Such a variable must not become
   * an alias or be folded away, since the equality posted for the declaration stays on it.
   *
   * @param v the variable
   * @return true if v is in a pair of {@link #declaredEqualities()}
   */
  public boolean isDeclaredEqual(IntVar v) {
    return declaredEqual.contains(v);
  }

  /**
   * Notes that the declaration of a set variable makes it equal to another one.
   *
   * @param x the declared variable
   * @param y the variable it is declared equal to
   */
  void noteDeclaredEquality(SetVar x, SetVar y) {
    declaredEqualSets.add(x);
    declaredEqualSets.add(y);
  }

  /**
   * Whether a declaration makes the set variable equal to another one. Such a variable must not be
   * left without constraints, since the equality posted for the declaration stays on it.
   *
   * @param v the set variable
   * @return true if a declaration makes v equal to another set variable
   */
  public boolean isDeclaredEqual(SetVar v) {
    return declaredEqualSets.contains(v);
  }

  /**
   * Adds the variables of the pairs declarations make equal. A detector that removes or merges
   * variables must keep them, like the variables of the alias table, since the equality posted for
   * a declaration is not among the model's constraint items.
   *
   * @param into the set the variables are added to
   */
  public void addDeclaredEqualities(Collection<IntVar> into) {
    for (IntVar[] pair : declaredEqualities) {
      into.add(pair[0]);
      into.add(pair[1]);
    }
  }

  /**
   * The declared bounds of a variable narrowed to JaCoP's range, or null for one not narrowed.
   *
   * @param v the variable
   * @return {low, high} as declared, or null
   */
  public long[] clampedDeclaredBounds(IntVar v) {
    for (ClampedDomain d : clampedDomains) {
      if (!d.unbounded() && variableTable.get(d.ident()) == v) {
        return declaredInterval(d.declared());
      }
    }
    return null;
  }

  /**
   * Tells whether a variable narrowed to JaCoP's range was declared with a list of values, also as
   * an element of an array, so that its declared bounds do not tell which values beyond the range
   * it may take.
   *
   * @param v the variable
   * @return true if its declared domain is a list that was narrowed
   */
  public boolean clampedDeclaredAsList(IntVar v) {
    for (ClampedDomain d : clampedDomains) {
      if (!d.list()) {
        continue;
      }
      if (variableTable.get(d.ident()) == v) {
        return true;
      }
      // an element of an array of variables declared with the list
      IntVar[] a = variableArrayTable.get(d.ident());
      if (a != null) {
        for (IntVar x : a) {
          if (x == v || getAlias(x) == v) {
            return true;
          }
        }
      }
    }
    return false;
  }

  /**
   * The bounds a variable was declared with, before the equalities of declarations narrowed them:
   * beyond JaCoP's range for a narrowed one, unbounded for one declared without bounds.
   *
   * @param v the variable
   * @return {low, high}
   */
  public long[] declaredMemberBounds(IntVar v) {
    long[] b = clampedDeclaredBounds(v);
    if (b != null) {
      return b;
    }
    b = boundsBeforeEquality.get(v);
    if (b == null) {
      b = new long[] {v.min(), v.max()};
    }
    return new long[] {
      b[0] <= IntDomain.MIN_INT ? -ClampedBounds.INF : b[0],
      b[1] >= IntDomain.MAX_INT ? ClampedBounds.INF : b[1]
    };
  }

  /**
   * Records that a variable holds the objective divided by a factor: its declared domain is no
   * longer narrowed, and its values are printed multiplied by the factor.
   *
   * @param v the variable
   * @param factor the factor
   */
  public void scale(IntVar v, long factor) {
    clampedDomains.removeIf(d -> variableTable.get(d.ident()) == v);
    objectiveScale = factor;
    scaledIdents.add(v.id());
  }

  /**
   * The factor the objective was divided by, 1 when it was not.
   *
   * @return the factor
   */
  public long objectiveScale() {
    return objectiveScale;
  }

  /**
   * The factor the values of an output variable are multiplied by when printed.
   *
   * @param ident the identifier of the variable
   * @return the factor, 1 for most variables
   */
  long outputScale(String ident) {
    return scaledIdents.contains(ident) ? objectiveScale : 1;
  }

  /**
   * The variables of the output arrays.
   *
   * @return the arrays
   */
  public List<Var[]> outputArrays() {
    List<Var[]> list = new ArrayList<>();
    for (OutputArrayAnnotation a : outputArray) {
      list.add(a.getArray());
    }
    return list;
  }

  // the domains of the variables as declared, by store index, when a domain was narrowed
  private int[] declaredMin;
  private int[] declaredMax;
  // the declared bounds of the narrowed variables, beyond JaCoP's range
  private final IdentityHashMap<IntVar, long[]> clampedDeclared = new IdentityHashMap<>();
  // the reasoning that may show the narrowing harmless, or null
  private ClampedBounds clampedBounds;
  // the narrowed products that may be posted saturated (SaturatedProducts), and those posted so
  private Set<IntVar> saturationCandidates = Set.of();
  private final Set<IntVar> saturatedProducts = Collections.newSetFromMap(new IdentityHashMap<>());

  /**
   * Records the domains of the variables as declared, before any constraint narrows them, when a
   * declared domain was narrowed to JaCoP's integer range.
   */
  public void recordDeclaredDomains() {
    if (clampedDomains.isEmpty()) {
      return;
    }
    int n = store.size();
    declaredMin = new int[n];
    declaredMax = new int[n];
    for (int i = 0; i < n; i++) {
      if (store.vars[i] instanceof IntVar v) {
        declaredMin[i] = v.min();
        declaredMax[i] = v.max();
      }
    }
    for (ClampedDomain d : clampedDomains) {
      long[] b = declaredInterval(d.declared());
      IntVar v = variableTable.get(d.ident());
      if (v != null) {
        clampedDeclared.put(v, b);
      }
      IntVar[] a = variableArrayTable.get(d.ident());
      if (a != null) {
        for (IntVar x : a) {
          clampedDeclared.put(x, b);
        }
      }
    }
  }

  private static long[] declaredInterval(String interval) {
    if (interval.equals("int")) {
      return new long[] {-ClampedBounds.INF, ClampedBounds.INF};
    }
    int dots = interval.indexOf("..");
    return new long[] {
      saturated(Parser.bigLiteral(interval.substring(0, dots).trim())),
      saturated(Parser.bigLiteral(interval.substring(dots + 2).trim()))
    };
  }

  private static long saturated(BigInteger b) {
    BigInteger inf = BigInteger.valueOf(ClampedBounds.INF);
    return b.max(inf.negate()).min(inf).longValue();
  }

  /**
   * The bounds of a variable as the model declares them: beyond JaCoP's range for a narrowed one,
   * unbounded for one created after the declarations that is not a constant.
   *
   * @param v the variable
   * @return {low, high}
   */
  public long[] declaredBounds(IntVar v) {
    long[] b = clampedDeclared.get(v);
    if (b != null) {
      return b;
    }
    if (v instanceof BooleanVar) {
      // a Boolean holds 0 or 1 wherever it was made
      return new long[] {0, 1};
    }
    int i = v.index();
    if (declaredMin != null && i >= 0 && i < declaredMin.length && store.vars[i] == v) {
      return new long[] {declaredMin[i], declaredMax[i]};
    }
    if (v.singleton() && constantTable.get(v.value()) == v) {
      return new long[] {v.value(), v.value()};
    }
    return new long[] {-ClampedBounds.INF, ClampedBounds.INF};
  }

  /**
   * The narrowed variables, as the constraints name them after aliases.
   *
   * @return the variables
   */
  public List<IntVar> narrowedVariables() {
    List<IntVar> list = new ArrayList<>();
    for (ClampedDomain d : clampedDomains) {
      IntVar v = getVariable(d.ident());
      if (v != null) {
        list.add(v);
      }
      IntVar[] a = variableArrayTable.get(d.ident());
      if (a != null) {
        for (IntVar x : a) {
          list.add(getAlias(x));
        }
      }
    }
    return list;
  }

  /**
   * Sets the narrowed products that may be posted saturated at the ends of JaCoP's range.
   *
   * @param products the products {@link SaturatedProducts} found
   */
  public void setSaturationCandidates(Set<IntVar> products) {
    saturationCandidates = products;
  }

  /**
   * Tells whether the product z of int_times is posted saturated at the ends of JaCoP's range, and
   * records that it is.
   *
   * @param z the product, after aliases
   * @return true if z is one of the products {@link SaturatedProducts} found
   */
  public boolean postSaturated(IntVar z) {
    if (!saturationCandidates.contains(z)) {
      return false;
    }
    saturatedProducts.add(z);
    return true;
  }

  /**
   * Tells whether some narrowed product may be posted saturated at the ends of JaCoP's range.
   *
   * @return true if {@link SaturatedProducts} found such a product
   */
  public boolean hasSaturationCandidates() {
    return !saturationCandidates.isEmpty();
  }

  /**
   * The products posted saturated at the ends of JaCoP's range.
   *
   * @return the products
   */
  public Set<IntVar> saturatedProducts() {
    return saturatedProducts;
  }

  /**
   * Sets the reasoning that may show the narrowing of declared domains harmless.
   *
   * @param bounds the reasoning
   */
  public void setClampedBounds(ClampedBounds bounds) {
    clampedBounds = bounds;
  }

  /**
   * Tells whether the narrowing cut off no solution whose objective is within the given bounds, by
   * {@link ClampedBounds}.
   *
   * @param objective the variable of the objective, or null
   * @param low the least value of the objective that matters
   * @param high the largest value of the objective that matters
   * @return true if it is shown harmless
   */
  boolean clampsHarmless(IntVar objective, long low, long high) {
    if (clampedBounds == null || setDomainsNarrowed) {
      return false;
    }
    if (objective == null || loadedVariables == null) {
      return clampedBounds.harmless(objective, low, high);
    }
    // presolve may make one variable of the copy stand for several of the loaded model, equal
    // only in the narrowed model (z = x + y with y fixed by the narrowing): each may be the
    // objective, so the narrowing must be harmless for all of them
    List<IntVar> loadedObjectives = loadedVariables.get(objective);
    if (loadedObjectives == null) {
      return false;
    }
    for (IntVar loadedObjective : loadedObjectives) {
      if (!clampedBounds.harmless(loadedObjective, low, high)) {
        return false;
      }
    }
    return true;
  }

  // the variables of the loaded model a variable of this copy (mapTo) stands for
  private List<IntVar> loaded(IntVar v) {
    if (loadedVariables == null) {
      return List.of(v);
    }
    List<IntVar> w = loadedVariables.get(v);
    return w != null ? w : List.of(v);
  }

  // for a copy made by mapTo after presolve: the variables of the loaded model, by their copies
  private IdentityHashMap<IntVar, List<IntVar>> loadedVariables;

  // notes that the copy c of a variable stands for the variables of the loaded model in w
  private void addLoaded(IntVar c, List<IntVar> w) {
    List<IntVar> list = loadedVariables.computeIfAbsent(c, _ -> new ArrayList<>());
    for (IntVar v : w) {
      if (!list.contains(v)) {
        list.add(v);
      }
    }
  }

  /**
   * Tells whether the rows of the model keep every narrowed domain within JaCoP's range, so that an
   * enumeration of the narrowed model finds every solution.
   *
   * @return true if the narrowing cut off no solution.
   */
  boolean clampsCutNoSolution() {
    return clampedBounds != null && !setDomainsNarrowed && clampedBounds.noSolutionCut();
  }

  /**
   * Tells whether a declared domain was narrowed to JaCoP's integer range. The search then covers
   * only part of the model: its solutions are solutions of the model, but a completed search proves
   * neither unsatisfiability nor, unless only the objective lost values worse than a solution
   * found, optimality.
   *
   * @return true if a declared domain was narrowed.
   */
  public boolean domainsClamped() {
    return !clampedDomains.isEmpty();
  }

  /**
   * Tells whether a domain declared with bounds was narrowed to JaCoP's integer range, leaving
   * aside the variables declared without bounds.
   *
   * @return true if a domain declared with bounds was narrowed.
   */
  public boolean boundedDomainsClamped() {
    for (ClampedDomain d : clampedDomains) {
      if (!d.unbounded()) {
        return true;
      }
    }
    return false;
  }

  /**
   * Tells whether a failure may come from the values cut off by narrowing domains to JaCoP's
   * integer range, so that it proves no unsatisfiability.
   *
   * @return false if no domain was narrowed, or only ones that the rows of the model show to lie
   *     within the range, as for a search that completes without a solution.
   */
  public boolean failureMayComeFromNarrowing() {
    if (unsatisfiableByArguments) {
      return false;
    }
    if (floatDomainsNarrowed()
        || floatWithoutBounds
        || constantBeyondRange()
        || variableBeyondRangeGiven) {
      return true;
    }
    return narrowingCutValues()
        && !clampsHarmless(null, -ClampedBounds.INF, ClampedBounds.INF)
        && !onlyBoundedAliasesNarrowed();
  }

  /**
   * Tells whether only the objective was narrowed, and only on its worse side, so that no value cut
   * off can be better than a solution found.
   *
   * @param objective the variable of the objective
   * @param minimize whether the objective is minimised
   * @return true if every narrowed domain is the objective's, cut on its worse side.
   */
  boolean onlyObjectiveWorseSideClamped(Var objective, boolean minimize) {
    if (loadedVariables != null
        && objective instanceof IntVar v
        && loaded(v).size() > 1
        && !clampedDomains.isEmpty()) {
      // the objective of this copy stands for several variables of the loaded model, equal only
      // in the narrowed model: a narrowed one of them need not be the objective
      return false;
    }
    for (ClampedDomain d : clampedDomains) {
      if (getVariable(d.ident()) != objective || (minimize ? d.low() : d.high())) {
        return false;
      }
    }
    return true;
  }

  /**
   * Returns the warning about domains narrowed to JaCoP's integer range.
   *
   * @return the warning, as a FlatZinc comment line.
   */
  String clampedDomainsWarning() {
    List<ClampedDomain> bounded = clampedDomains.stream().filter(d -> !d.unbounded()).toList();
    int n = bounded.size();
    ClampedDomain first = bounded.getFirst();
    return "%% Warning: "
        + n
        + (n == 1 ? " variable domain reaches" : " variable domains reach")
        + " beyond JaCoP's integer range "
        + IntDomain.MIN_INT
        + ".."
        + IntDomain.MAX_INT
        + " and "
        + (n == 1 ? "was" : "were")
        + " narrowed to it (first: "
        + first.ident()
        + " "
        + first.declared()
        + "); a completed search is reported as optimal only if the objective alone lost values"
        + " worse than its solutions, and never as unsatisfiable";
  }

  /**
   * Returns the on_restart built-ins of the model, created at the first call.
   *
   * @return the on_restart built-ins.
   */
  public OnRestart onRestart() {
    if (onRestart == null) {
      onRestart = new OnRestart();
    }
    return onRestart;
  }

  /**
   * Returns a constant integer variable for the given value.
   *
   * @param c the constant value
   * @return the constant integer variable
   */
  public IntVar getConstant(int c) {
    IntVar v = constantTable.get(c);

    if (v == null) {
      // a SmallDenseDomain within 63 of Integer.MAX_VALUE does not hold its value: a constant
      // beyond JaCoP's range, such as the constant of a linear row, keeps it in an IntervalDomain
      v =
          c < IntDomain.MIN_INT || c > IntDomain.MAX_INT
              ? new IntVar(store, new IntervalDomain(c, c))
              : new IntVar(store, c, c);
      constantTable.put(c, v);
    }

    return v;
  }

  /**
   * Returns a constant integer variable for a constant that the model gives where a variable is
   * expected. A constant beyond JaCoP's integer range, given to a constraint as it is translated,
   * is noted: most constraints expect the domains of their variables within the range and may fail
   * on it, so that a completed search proves neither unsatisfiability nor that all solutions were
   * found.
   *
   * @param c the constant value
   * @return the constant integer variable
   */
  public IntVar getModelConstant(int c) {
    checkModelConstant(c);
    return getConstant(c);
  }

  private void checkModelConstant(int c) {
    if ((c < IntDomain.MIN_INT || c > IntDomain.MAX_INT)
        && generatingConstraint > 0
        && !constantBeyondRange) {
      constantBeyondRange = true;
      FzConsole.printlnWarningErr(
          "%% Warning: the constant "
              + c
              + " lies beyond JaCoP's integer range "
              + IntDomain.MIN_INT
              + ".."
              + IntDomain.MAX_INT
              + " where a variable is expected; a completed search is reported neither as"
              + " unsatisfiable nor as complete");
    }
  }

  /**
   * Returns a constant boolean variable for the given value.
   *
   * @param c the constant value (0 or 1)
   * @return the constant boolean variable
   */
  public BooleanVar getConstantBoolean(int c) {
    BooleanVar v = constantTableBoolean.get(c);

    if (v == null) {
      v = new BooleanVar(store, c, c);
      constantTableBoolean.put(c, v);
    }

    return v;
  }

  /**
   * Returns a constant float variable for the given value.
   *
   * @param c the constant value
   * @return the constant float variable
   */
  public FloatVar getFloatConstant(double c) {
    FloatVar v = constantFloatTable.get(c);

    if (v == null) {
      v = new FloatVar(store, c, c);
      constantFloatTable.put(c, v);
    }

    return v;
  }

  /**
   * Adds an alias relationship between two integer variables.
   *
   * @param b the boolean/integer variable that is an alias
   * @param v the variable being aliased
   */
  public void addAlias(IntVar b, IntVar v) {
    IntVar x = aliasTable.get(v);
    if (x == null) {
      putAlias(v, b);
      aliasTargets.add(b);
    } else {
      FzConsole.printlnWarningErr("%% Double int var alias for bool var");
    }
  }

  /**
   * Makes a variable an alias of another one, together with the variables that are aliases of it.
   *
   * @param to the variable that stays.
   * @param from the variable that becomes an alias of {@code to}.
   * @param aliasesOfFrom the variables whose alias is {@code from}.
   */
  public void mergeAlias(IntVar to, IntVar from, List<IntVar> aliasesOfFrom) {
    for (IntVar v : aliasesOfFrom) {
      putAlias(v, to);
    }
    aliasTargets.remove(from);
    if (!aliasesOfFrom.isEmpty()) {
      aliasTargets.add(to);
    }
    addAlias(to, from);
  }

  /**
   * Tells whether integer variables are aliases of a variable.
   *
   * @param b the variable
   * @return true if some integer variable is an alias of b
   */
  public boolean isAliasTarget(IntVar b) {
    return aliasTargets.contains(b);
  }

  /**
   * Returns whether the identity names a parameter, a variable or an array of the model, of any
   * type, so that a pass of the front end that names an array of its own takes another identity.
   *
   * @param ident the identity
   * @return true when the model or a pass declared it
   */
  public boolean isIdentifier(String ident) {
    return intTable.containsKey(ident)
        || floatTable.containsKey(ident)
        || intArrayTable.containsKey(ident)
        || floatArrayTable.containsKey(ident)
        || setTable.containsKey(ident)
        || setArrayTable.containsKey(ident)
        || variableTable.containsKey(ident)
        || variableArrayTable.containsKey(ident)
        || variableFloatTable.containsKey(ident)
        || variableFloatArrayTable.containsKey(ident)
        || setVariableTable.containsKey(ident)
        || setVariableArrayTable.containsKey(ident);
  }

  /**
   * Returns whether the variable of the given identity was merged into another one as its alias, as
   * the integer of {@code bool2int} is merged into its Boolean.
   *
   * @param ident the identity of the variable
   * @return true when the identity names an alias of another variable
   */
  public boolean isAlias(String ident) {
    IntVar v = variableTable.get(ident);
    return v != null && aliasTable.containsKey(v);
  }

  /**
   * Makes constraints parsed from now on use a view in place of a variable.
   *
   * @param v the variable.
   * @param view the view that stands for it, a variable whose value determines that of v.
   */
  public void replaceByView(IntVar v, AffineView view) {
    putAlias(v, view);
  }

  private void putAlias(IntVar v, IntVar to) {
    aliasLog.add(v);
    aliasTable.put(v, to);
    int i = v.index();
    if (i >= 0) {
      if (i >= aliasKeys.length) {
        int n = Math.max(i + 1, 2 * aliasKeys.length);
        aliasKeys = Arrays.copyOf(aliasKeys, n);
        aliasValues = Arrays.copyOf(aliasValues, n);
      }
      sharedAliasIndex |= aliasKeys[i] != null && aliasKeys[i] != v;
      aliasKeys[i] = v;
      aliasValues[i] = to;
    }
  }

  /**
   * Returns the alias for a variable, or the variable itself if no alias exists.
   *
   * @param b the variable to look up
   * @return the alias variable or the original variable
   */
  public IntVar getAlias(IntVar b) {
    if (b == null) {
      return null;
    }
    int i = b.index();
    if (i >= 0 && !sharedAliasIndex) {
      return i < aliasKeys.length && aliasKeys[i] == b ? aliasValues[i] : b;
    }
    IntVar v = aliasTable.get(b);
    if (v == null) {
      return b;
    } else {
      return v;
    }
  }

  /**
   * Returns a copy of these tables over other variables, for example over the variables of a store
   * derived by presolve. Parameters are shared, every variable is mapped, and constants created
   * later go into the map's target store.
   *
   * @param map the mapping of every variable of these tables.
   * @return the mapped tables.
   */
  Tables mapTo(VarMap map) {
    Tables t = new Tables(map.target());
    mapValues(constantTable, t.constantTable, map);
    mapValues(constantTableBoolean, t.constantTableBoolean, map);
    mapValues(constantFloatTable, t.constantFloatTable, map);
    aliasTable.forEach((k, v) -> t.mapAlias(map.get(k), map.get(v)));
    aliasTargets.forEach(v -> t.aliasTargets.add(map.get(v)));
    t.intTable.putAll(intTable);
    t.floatTable.putAll(floatTable);
    t.intArrayTable.putAll(intArrayTable);
    t.floatArrayTable.putAll(floatArrayTable);
    t.setTable.putAll(setTable);
    t.setArrayTable.putAll(setArrayTable);
    mapValues(variableTable, t.variableTable, map);
    mapArrays(variableArrayTable, t.variableArrayTable, map);
    mapValues(variableFloatTable, t.variableFloatTable, map);
    mapArrays(variableFloatArrayTable, t.variableFloatArrayTable, map);
    mapValues(setVariableTable, t.setVariableTable, map);
    mapArrays(setVariableArrayTable, t.setVariableArrayTable, map);
    t.outputVariables.addAll(map.get(outputVariables));
    for (OutputArrayAnnotation a : outputArray) {
      OutputArrayAnnotation mapped = new OutputArrayAnnotation(a.id, a.indexes);
      mapped.setArray(map.get(a.getArray()));
      t.outputArray.add(mapped);
    }
    t.defaultSearchVariables.addAll(map.get(defaultSearchVariables));
    t.searchFirst.addAll(map.get(searchFirst));
    t.defaultSearchFloatVariables.addAll(map.get(defaultSearchFloatVariables));
    t.defaultSearchSetVariables.addAll(map.get(defaultSearchSetVariables));
    defaultSearchArrays.forEach(a -> t.defaultSearchArrays.add(map.get(a)));
    defaultSearchFloatArrays.forEach(a -> t.defaultSearchFloatArrays.add(map.get(a)));
    defaultSearchSetArrays.forEach(a -> t.defaultSearchSetArrays.add(map.get(a)));
    t.definedVariables.addAll(map.get(definedVariables));
    t.halfDefinedVariables.addAll(map.get(halfDefinedVariables));
    t.valueLiterals.addAll(map.get(valueLiterals));
    t.valueLiteralVariables.addAll(map.get(valueLiteralVariables));
    t.introducedFloatVariables.addAll(map.get(introducedFloatVariables));
    t.functionalFloatVariables.addAll(map.get(functionalFloatVariables));
    functionalFloatArguments.forEach(
        (k, v) -> t.functionalFloatArguments.put(map.get(k), map.get(v)));
    t.unboundedFloatVariables.addAll(map.get(unboundedFloatVariables));
    t.unusedVariables.addAll(map.get(unusedVariables));
    t.symmetryConstrained.addAll(map.get(symmetryConstrained));
    t.auxiliaryVariables.addAll(map.get(auxiliaryVariables));
    t.splitSums.addAll(map.get(splitSums));
    t.splitCounts.addAll(map.get(splitCounts));
    t.searchAnnotated = searchAnnotated;
    t.overlapSetRows = overlapSetRows;
    t.overlapSetRowsDefined.addAll(map.get(overlapSetRowsDefined));
    for (LinearForm f : overlapUnitRows) {
      IntVar[] vs = new IntVar[f.vars().length];
      for (int k = 0; k < vs.length; k++) {
        vs[k] = map.get(f.vars()[k]);
      }
      t.overlapUnitRows.add(new LinearForm(vs, f.weights(), f.c(), f.relation()));
    }
    lnsRoutes.forEach(r -> t.lnsRoutes.add(r.copy(map)));
    for (IntVar[] x : lnsSuccessors) {
      IntVar[] y = new IntVar[x.length];
      for (int k = 0; k < y.length; k++) {
        y[k] = map.get(x[k]);
      }
      t.lnsSuccessors.add(y);
    }
    Set<Var> eliminated = eliminatedVariables();
    if (!eliminated.isEmpty()) {
      t.eliminatedCopies = Collections.newSetFromMap(new IdentityHashMap<>());
      for (Var v : eliminated) {
        Var c = map.get(v);
        if (c != null) {
          t.eliminatedCopies.add(c);
        }
      }
    }
    t.zeroSums = zeroSums == null ? null : zeroSums.copy(map);
    t.indexDisjunctions = indexDisjunctions == null ? null : indexDisjunctions.copy(map);
    // the built-ins of on_restart fix variables of the searched store at the root of every run
    t.onRestart = onRestart == null ? null : onRestart.copy(map);
    t.objectiveScale = objectiveScale;
    t.scaledIdents.addAll(scaledIdents);
    // the narrowing of declared domains cuts values off the model, whatever store is searched: a
    // completed search of the copy proves neither unsatisfiability nor optimality either
    t.clampedDomains.addAll(clampedDomains);
    t.exactClampedArrays.addAll(exactClampedArrays);
    t.floatDomainsNarrowed = floatDomainsNarrowed;
    t.expArguments.addAll(map.get(expArguments));
    t.expResults.addAll(map.get(expResults));
    constantFactors.forEach(v -> t.constantFactors.add(map.get(v)));
    t.inexactFloatChecks.addAll(inexactFloatChecks);
    t.floatWithoutBounds = floatWithoutBounds;
    t.setDomainsNarrowed = setDomainsNarrowed;
    t.constantBeyondRange = constantBeyondRange;
    t.arraysBeyondRange.addAll(arraysBeyondRange);
    t.variableBeyondRangeGiven = variableBeyondRangeGiven;
    t.initialValueBeyondRange = initialValueBeyondRange;
    // the reasoning over the rows of the loaded model, asked about the loaded objective
    t.clampedBounds = clampedBounds;
    if (clampedBounds != null) {
      t.loadedVariables = new IdentityHashMap<>();
      variableTable.forEach((k, v) -> t.addLoaded(map.get(v), loaded(v)));
      aliasTable.forEach(
          (k, v) -> {
            t.addLoaded(map.get(k), loaded(k));
            t.addLoaded(map.get(v), loaded(v));
          });
    }
    t.numberBoolVariables = numberBoolVariables;
    t.numberFloatVariables = numberFloatVariables;
    t.numberSetVariables = numberSetVariables;
    return t;
  }

  /**
   * Copies an alias into tables mapped by presolve. Presolve may merge an alias and its variable
   * into one variable of the child store (int_eq(y, x) with y an alias of x), and that variable is
   * no alias of itself: kept, it was a search variable listed as an alias, which the default search
   * took for a Boolean.
   */
  private void mapAlias(IntVar alias, IntVar to) {
    if (alias != to) {
      putAlias(alias, to);
    }
  }

  private static <K, V extends Var> void mapValues(Map<K, V> from, Map<K, V> to, VarMap map) {
    from.forEach((k, v) -> to.put(k, map.get(v)));
  }

  private static <K, V extends Var> void mapArrays(Map<K, V[]> from, Map<K, V[]> to, VarMap map) {
    from.forEach((k, v) -> to.put(k, map.get(v)));
  }

  /**
   * Removes variables from the default search, which labels every variable without an annotation.
   *
   * @param vars the variables, which no constraint needs fixed.
   */
  void removeFromDefaultSearch(Set<Var> vars) {
    defaultSearchVariables.removeIf(vars::contains);
    defaultSearchArrays.replaceAll(
        a -> Arrays.stream(a).filter(v -> !vars.contains(v)).toArray(n -> Arrays.copyOf(a, n)));
    defaultSearchSetVariables.removeIf(vars::contains);
    defaultSearchSetArrays.replaceAll(
        a -> Arrays.stream(a).filter(v -> !vars.contains(v)).toArray(n -> Arrays.copyOf(a, n)));
  }

  /**
   * The Booleans that stand in the search for the 0..1 integer variables made their aliases, so
   * that default search orders them as it ordered those integer variables.
   */
  final Set<IntVar> searchedAsIntegers = new HashSet<>();

  /** The 0..1 integer variables made aliases of Booleans by int_eq_reif(x, 1, b). */
  final Set<IntVar> binaryEqAliases = new LinkedHashSet<>();

  /**
   * Replaces the 0..1 integer variables made aliases of Booleans by their Booleans in the search.
   */
  void searchAliasTargets(Set<IntVar> aliases) {
    if (aliases.isEmpty()) {
      return;
    }
    Set<Var> seen = new HashSet<>();
    List<Var> search = new ArrayList<>(defaultSearchVariables.size());
    for (Var v : defaultSearchVariables) {
      Var w = v;
      if (v instanceof IntVar x && aliases.contains(x)) {
        w = aliasTable.get(x);
        searchedAsIntegers.add((IntVar) w);
      }
      if (seen.add(w)) {
        search.add(w);
      }
    }
    defaultSearchVariables.clear();
    defaultSearchVariables.addAll(search);
  }

  /** Removes aliased variables from the search variable collection. */
  public void removeAliasFromSearch() {

    defaultSearchVariables.removeIf(aliasTable::containsKey);
  }

  /**
   * It adds an int parameter.
   *
   * @param ident the identity of the added int parameter.
   * @param val the value of the parameter.
   */
  public void addInt(String ident, int val) {
    intTable.put(ident, val);
  }

  /**
   * It returns an int parameter of a given identity.
   *
   * @param ident the identify of the parameter.
   * @return the int value of the specified parameter.
   */
  public int getInt(String ident) {
    Integer iVal = intTable.get(ident);
    if (iVal != null) {
      return iVal;
    } else {
      throw new IllegalArgumentException(
          "Symbol \"" + ident + "\" does not have assigned value when refered; execution aborted");
    }
  }

  /**
   * It returns an Integer parameter of a given identity.
   *
   * @param ident the identify of the parameter.
   * @return the int value of the specified parameter.
   */
  public Integer checkInt(String ident) {
    return intTable.get(ident);
  }

  /**
   * It adds an float parameter.
   *
   * @param ident the identity of the added int parameter.
   * @param val the value of the parameter.
   */
  public void addFloat(String ident, double val) {
    floatTable.put(ident, val);
  }

  /**
   * It returns an float parameter of a given identity.
   *
   * @param ident the identify of the parameter.
   * @return the double value of the specified parameter.
   */
  public double getFloat(String ident) {
    Double dVal = floatTable.get(ident);
    if (dVal != null) {
      return dVal;
    } else {
      throw new IllegalArgumentException(
          "Symbol \"" + ident + "\" does not have assigned value when refered; execution aborted");
    }
  }

  /**
   * It returns an Double parameter of a given identity.
   *
   * @param ident the identify of the parameter.
   * @return the Double value of the specified parameter.
   */
  public Double checkFloat(String ident) {
    return floatTable.get(ident);
  }

  /**
   * It stores an int array.
   *
   * @param ident the identity of the stored array.
   * @param array the array being stored.
   */
  public void addIntArray(String ident, int[] array) {
    if (array != null && array.length >= INTERNED_ARRAY_LENGTH) {
      array = internedIntArrays.computeIfAbsent(new IntArrayContents(array), k -> k).array();
    }
    intArrayTable.put(ident, array);
  }

  /**
   * Arrays of integer parameters of at least this length are kept once for each content. MiniZinc
   * writes a table posted on many scopes as a separate array for each constraint: Steiner3-11 (XCSP
   * 2026) has 153 copies of one table of 5 million entries, 3 GB as separate arrays.
   */
  static final int INTERNED_ARRAY_LENGTH = 1024;

  // the long arrays of integer parameters read so far, by content
  private final Map<IntArrayContents, IntArrayContents> internedIntArrays = new HashMap<>();

  /** An array of integers compared by content. */
  private record IntArrayContents(int[] array, int hash) {
    IntArrayContents(int[] array) {
      this(array, Arrays.hashCode(array));
    }

    @Override
    public boolean equals(Object o) {
      return o instanceof IntArrayContents(int[] other, int otherHash)
          && otherHash == hash
          && Arrays.equals(other, array);
    }

    @Override
    public int hashCode() {
      return hash;
    }

    @Override
    public String toString() {
      return "IntArrayContents[length=" + array.length + ", hash=" + hash + "]";
    }
  }

  /**
   * It obtains the int array of the given unique identity.
   *
   * @param ident the identity of the required array.
   * @return the int array with the specified identity.
   */
  public int[] getIntArray(String ident) {
    return intArrayTable.get(ident);
  }

  /**
   * It tells whether the given identity names an empty array of any type: MiniZinc writes one empty
   * array for all the empty arrays of a call, so an empty array of variables may stand where an
   * array of parameters is expected and the other way round.
   *
   * @param ident the identity of the array.
   * @return true when the identity names an array of length zero.
   */
  public boolean isEmptyArray(String ident) {
    return isEmpty(intArrayTable.get(ident))
        || isEmpty(floatArrayTable.get(ident))
        || isEmpty(setArrayTable.get(ident))
        || isEmpty(variableArrayTable.get(ident))
        || isEmpty(variableFloatArrayTable.get(ident))
        || isEmpty(setVariableArrayTable.get(ident));
  }

  private static boolean isEmpty(Object a) {
    return switch (a) {
      case int[] v -> v.length == 0;
      case double[] v -> v.length == 0;
      case Object[] v -> v.length == 0;
      case null, default -> false;
    };
  }

  /**
   * It adds a set of the given identity.
   *
   * @param ident the identity of the set being added.
   * @param val the set being added.
   */
  public void addSet(String ident, IntDomain val) {
    setTable.put(ident, val);
  }

  /**
   * It returns the set of the given identity.
   *
   * @param ident the identity of the searched set.
   * @return the set of the given identity.
   */
  public IntDomain getSet(String ident) {
    return setTable.get(ident);
  }

  /**
   * It adds the set array to the storage.
   *
   * @param ident the identity of the added set array.
   * @param array the array being added.
   */
  public void addSetArray(String ident, IntDomain[] array) {
    if (array != null && array.length >= INTERNED_ARRAY_LENGTH) {
      array = internedSetArrays.computeIfAbsent(new SetArrayContents(array), k -> k).array();
    }
    setArrayTable.put(ident, array);
  }

  // the long arrays of set parameters read so far, by content: MiniZinc writes the label sets of an
  // MDD again for every constraint that uses it (WordDesign2-words-mdd-025, XCSP 2023: 31 copies of
  // 1.8 million sets, 230 MB each)
  private final Map<SetArrayContents, SetArrayContents> internedSetArrays = new HashMap<>();

  /** An array of sets compared by content. */
  private record SetArrayContents(IntDomain[] array, int hash) {
    SetArrayContents(IntDomain[] array) {
      this(array, hash(array));
    }

    private static int hash(IntDomain[] array) {
      int h = 1;
      for (IntDomain d : array) {
        h = 31 * h + (d == null || d.isEmpty() ? 0 : 31 * (31 * d.min() + d.max()) + d.getSize());
      }
      return h;
    }

    @Override
    public boolean equals(Object o) {
      if (!(o instanceof SetArrayContents(IntDomain[] other, int otherHash))
          || otherHash != hash
          || other.length != array.length) {
        return false;
      }
      for (int i = 0; i < array.length; i++) {
        IntDomain a = array[i];
        IntDomain b = other[i];
        if (a != b && (a == null || b == null || !a.eq(b))) {
          return false;
        }
      }
      return true;
    }

    @Override
    public int hashCode() {
      return hash;
    }

    @Override
    public String toString() {
      return "SetArrayContents[length=" + array.length + ", hash=" + hash + "]";
    }
  }

  /**
   * It returns the set array of the given id.
   *
   * @param ident the unique id of the looked for set array.
   * @return the set array of the given identity.
   */
  public IntDomain[] getSetArray(String ident) {
    return setArrayTable.get(ident);
  }

  /**
   * Stores a float array with the given identifier.
   *
   * @param ident the identity of the stored array
   * @param array the float array being stored
   */
  public void addFloatArray(String ident, double[] array) {
    // already exists ";
    floatArrayTable.put(ident, array);
  }

  /**
   * It obtains the int array of the given unique identity.
   *
   * @param ident the identity of the required array.
   * @return the int array with the specified identity.
   */
  public double[] getFloatArray(String ident) {
    return floatArrayTable.get(ident);
  }

  /**
   * It adds a variable with a given identity to the storage.
   *
   * @param ident the identity of the added variable.
   * @param v the variable being added.
   */
  public void addVariable(String ident, IntVar v) {
    variableTable.put(ident, v);
  }

  /**
   * It returns the variable of the given identity.
   *
   * @param ident the identity of the returned variable.
   * @return the variable of the given identity.
   */
  public IntVar getVariable(String ident) {
    return getAlias(variableTable.get(ident));
  }

  /**
   * It returns the variable an identifier node names, as {@link #getVariable(String)} does with its
   * identifier, reading the variable kept by the identifier while it is of the store of these
   * tables.
   *
   * @param node the node of an identifier.
   * @return the variable of the identifier, or null when it names no variable.
   */
  public IntVar getVariable(ASTScalarFlatExpr node) {
    Ident ident = node.ident();
    if (ident == null) {
      return getVariable(node.getIdent());
    }
    IntVar v = ident.variable;
    // a variable of the store of these tables is the one the name was declared as: variableTable
    // only grows, and mapTo gives tables over another store
    if (v == null || v.store != store || store == null) {
      v = variableTable.get(ident.name);
      if (v == null) {
        return null;
      }
      ident.variable = v;
    }
    return getAlias(v);
  }

  /**
   * It adds a variable with a given identity to the storage.
   *
   * @param ident the identity of the added variable.
   * @param v the variable being added.
   */
  public void addFloatVariable(String ident, FloatVar v) {
    variableFloatTable.put(ident, v);
  }

  /**
   * It returns the variable of the given identity.
   *
   * @param ident the identity of the returned variable.
   * @return the variable of the given identity.
   */
  public FloatVar getFloatVariable(String ident) {
    return variableFloatTable.get(ident);
  }

  /**
   * It adds a variable array to the storage.
   *
   * @param ident the identity of the added variable array.
   * @param array the array of variables being added.
   */
  public void addVariableArray(String ident, IntVar[] array) {
    variableArrayTable.put(ident, array);
    for (IntVar v : array) {
      if (v.min() < IntDomain.MIN_INT || v.max() > IntDomain.MAX_INT) {
        arraysBeyondRange.add(ident);
        break;
      }
    }
  }

  /**
   * It returns the variable array of the given identity.
   *
   * @param ident the identity of the returned variable array.
   * @return the variable array of the given identity.
   */
  public IntVar[] getVariableArray(String ident) {
    return getVariableArray(ident, true);
  }

  /**
   * It returns the variable array of the given identity.
   *
   * @param ident the identity of the returned variable array.
   * @param whole false when only one element of the array is read, which the caller checks with
   *     {@link #checkModelVariable(IntVar)}
   * @return the variable array of the given identity.
   */
  public IntVar[] getVariableArray(String ident, boolean whole) {
    return getVariableArray(ident, whole, true);
  }

  /**
   * It returns the variable array of the given identity.
   *
   * @param ident the identity of the returned variable array.
   * @param whole false when only one element of the array is read, which the caller checks with
   *     {@link #checkModelVariable(IntVar)}
   * @param note false when the caller decides exactly what it reads from an element beyond JaCoP's
   *     integer range, so the constants of an int array are not noted
   * @return the variable array of the given identity.
   */
  public IntVar[] getVariableArray(String ident, boolean whole, boolean note) {
    IntVar[] a = variableArrayTable.get(ident);
    if (a == null) {
      int[] intA = intArrayTable.get(ident);
      if (intA != null) {
        a = constantArrayTable.get(ident);
        if (a == null) {
          a = new IntVar[intA.length];
          for (int i = 0; i < intA.length; i++) {
            a[i] = getConstant(intA[i]);
          }
          constantArrayTable.put(ident, a);
        }
        // an array found within JaCoP's range once is not checked again at each access of one
        // element
        if (note
            && generatingConstraint > 0
            && !constantBeyondRange
            && !constantsInRange.contains(intA)) {
          for (int c : intA) {
            checkModelConstant(c);
          }
          if (!constantBeyondRange) {
            constantsInRange.add(intA);
          }
        }
      } else {
        return null;
      }
    } else {
      resolveAliases(a);
      if (whole && generatingConstraint > 0 && arraysBeyondRange.contains(ident)) {
        variableBeyondRangeGiven = true;
      }
    }
    return a;
  }

  /**
   * Replaces each element of the array by its alias, as a pass over the whole array would, but
   * visits only the elements that may have an alias: those given one since the last resolution of
   * the array, and those whose alias had an alias then.
   */
  private void resolveAliases(IntVar[] a) {
    ArrayAliases state = arrayAliases.get(a);
    int fresh = state == null ? 0 : aliasLog.size() - state.synced;
    if (state != null && fresh == 0 && state.unstable.length == 0) {
      return;
    }
    if (state == null || fresh + state.unstable.length >= a.length / 4) {
      for (int i = 0; i < a.length; i++) {
        IntVar x = getAlias(a[i]);
        if (x != a[i]) {
          a[i] = x;
          if (state != null && state.positions != null) {
            state.addPosition(x, i);
          }
        }
      }
      if (state == null) {
        state = new ArrayAliases();
        arrayAliases.put(a, state);
      }
      int[] unstable = new int[a.length];
      int n = 0;
      for (int i = 0; i < a.length; i++) {
        if (getAlias(a[i]) != a[i]) {
          unstable[n++] = i;
        }
      }
      state.unstable = Arrays.copyOf(unstable, n);
      state.synced = aliasLog.size();
      return;
    }
    if (state.positions == null) {
      state.positions = new IdentityHashMap<>();
      for (int i = 0; i < a.length; i++) {
        state.addPosition(a[i], i);
      }
    }
    // the positions to resolve, each once
    int[] candidates = Arrays.copyOf(state.unstable, state.unstable.length + 4);
    int n = state.unstable.length;
    for (int k = state.synced; k < aliasLog.size(); k++) {
      IntVar v = aliasLog.get(k);
      int[] list = state.positions.get(v);
      if (list == null) {
        continue;
      }
      for (int j = 1; j <= list[0]; j++) {
        if (a[list[j]] == v) {
          if (n == candidates.length) {
            candidates = Arrays.copyOf(candidates, 2 * n);
          }
          candidates[n++] = list[j];
        }
      }
    }
    Arrays.sort(candidates, 0, n);
    int[] unstable = new int[n];
    int u = 0;
    for (int k = 0; k < n; k++) {
      int p = candidates[k];
      if (k > 0 && candidates[k - 1] == p) {
        continue;
      }
      IntVar x = getAlias(a[p]);
      if (x != a[p]) {
        a[p] = x;
        state.addPosition(x, p);
      }
      if (getAlias(a[p]) != a[p]) {
        unstable[u++] = p;
      }
    }
    state.unstable = Arrays.copyOf(unstable, u);
    state.synced = aliasLog.size();
  }

  /**
   * It forgets the arrays of parameters read as arrays of constants by {@link
   * #getVariableArray(String)}, once the constraints are posted.
   */
  void releaseConstantArrays() {
    constantArrayTable.clear();
  }

  /**
   * It returns the array of variables of the given identity, or null if there is none. Unlike
   * {@link #getVariableArray(String)} it does not read an array of integer parameters as an array
   * of constants, so the passes that look for the variables of the constraints skip the tables:
   * reading a table of millions of entries as constants cost an array of millions of references at
   * every look and made one constant variable for each distinct value of the table (84,000 on
   * CrosswordDesign-09, XCSP 2026, each then a variable of LCG).
   *
   * @param ident the identity of the array.
   * @return the array of variables, or null if ident is not an array of variables.
   */
  public IntVar[] getDeclaredVariableArray(String ident) {
    return variableArrayTable.containsKey(ident) ? getVariableArray(ident) : null;
  }

  /**
   * Returns the length of the array of the given identity, of any type, without reading it as an
   * array of variables or constants (which would add constants or set variables to the store).
   *
   * @param ident the identity of the array.
   * @return the length of the array, or -1 if ident is no array.
   */
  public int arrayLength(String ident) {
    Object[] tables = {
      intArrayTable.get(ident),
      variableArrayTable.get(ident),
      setArrayTable.get(ident),
      floatArrayTable.get(ident),
      variableFloatArrayTable.get(ident),
      setVariableArrayTable.get(ident)
    };
    for (Object a : tables) {
      if (a != null) {
        return java.lang.reflect.Array.getLength(a);
      }
    }
    return -1;
  }

  /**
   * It adds a float variable array to the storage.
   *
   * @param ident the identity of the added variable array.
   * @param array the array of variables being added.
   */
  public void addVariableFloatArray(String ident, FloatVar[] array) {
    variableFloatArrayTable.put(ident, array);
  }

  /**
   * It returns the float variable array of the given identity.
   *
   * @param ident the identity of the returned variable array.
   * @return the variable array of the given identity, null for a parameter array or another name.
   */
  public FloatVar[] floatVariableArray(String ident) {
    return variableFloatArrayTable.get(ident);
  }

  /**
   * It returns the float variable array of the given identity.
   *
   * @param ident the identity of the returned variable array.
   * @return the variable array of the given identity.
   */
  public FloatVar[] getVariableFloatArray(String ident) {
    FloatVar[] a = variableFloatArrayTable.get(ident);
    if (a == null) {
      double[] floatA = floatArrayTable.get(ident);
      if (floatA != null) {
        a = new FloatVar[floatA.length];
        for (int i = 0; i < floatA.length; i++) {
          a[i] = getFloatConstant(floatA[i]); // new FloatVar(store, floatA[i], floatA[i]);
        }
      } else if (isEmptyArray(ident)) {
        // an empty array of another type stands for an empty one of this type
        a = new FloatVar[0];
      } else {
        throw new IllegalArgumentException("Array identifier does not exist: " + ident);
      }
    }
    return a;
  }

  /**
   * It adds the set variable of the given identity.
   *
   * @param ident the identity of the added set variable.
   * @param v the set variable being added.
   */
  public void addSetVariable(String ident, SetVar v) {
    setVariableTable.put(ident, v);
  }

  /**
   * It returns the set variable of the given identity.
   *
   * @param ident the identity of the returned set variable.
   * @return the set variable of the given identity.
   */
  public SetVar getSetVariable(String ident) {
    return setVariableTable.get(ident);
  }

  /**
   * It stores the array of the set variables with the specified identity.
   *
   * @param ident the identity of the stored array of set variables.
   * @param array the array of set variables being added.
   */
  public void addSetVariableArray(String ident, SetVar[] array) {
    setVariableArrayTable.put(ident, array);
  }

  /**
   * It returns the array of set variables of the given identity.
   *
   * @param ident the identity of the returned array of set variables.
   * @return the array of set variables with the given identity.
   */
  /**
   * It returns the array of set variables of the given identity, if there is one.
   *
   * @param ident the identity of the array.
   * @return the array of set variables, or null when no array of set variables has that identity.
   */
  public SetVar[] getSetVariableArrayOrNull(String ident) {
    return setVariableArrayTable.get(ident);
  }

  /**
   * It returns the array of set variables of the given identity.
   *
   * @param ident the identity of the returned array of set variables.
   * @return the array of set variables with the given identity, or null when no array of sets has
   *     that identity.
   */
  public SetVar[] getSetVariableArray(String ident) {
    SetVar[] a = setVariableArrayTable.get(ident);
    if (a == null) {
      IntDomain[] setA = setArrayTable.get(ident);
      if (setA == null) {
        // an empty array of another type stands for an empty one of this type
        return isEmptyArray(ident) ? new SetVar[0] : null;
      }
      a = new SetVar[setA.length];
      for (int i = 0; i < setA.length; i++) {
        a[i] = new SetVar(store, new BoundSetDomain(setA[i], setA[i]));
      }
    }
    return a;
  }

  /**
   * It adds an output variable.
   *
   * @param v the output variable being added.
   */
  public void addOutVar(Var v) {
    outputVariables.add(v);
  }

  /**
   * The output variables and the variables of the output arrays now, as a set by identity: a
   * snapshot for callers that test many variables, where {@link #isOutput} scans every output array
   * (n * m tests over the 37,000 variables of gfd-schedule n180f7d50m30k18).
   *
   * @return the variables, a new set
   */
  public java.util.Set<Var> outputSnapshot() {
    java.util.Set<Var> set = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
    set.addAll(outputVariables);
    for (OutputArrayAnnotation oa : outputArray) {
      set.addAll(java.util.Arrays.asList(oa.getArray()));
    }
    return set;
  }

  /**
   * It checks whether a variable is output variable.
   *
   * @param v the variable to be checked.
   * @return true if variable is output, false otherwise
   */
  public boolean isOutput(Var v) {
    if (outputSet == null
        || outputSetVariables != outputVariables.size()
        || outputSetArrays != outputArray.size()) {
      // the lists only grow; a scan of both per call made the output check of every alias
      // quadratic (a third of the set-up of PB 2012 ped2.B.recomb1, 164k aliases)
      Set<Var> all = Collections.newSetFromMap(new IdentityHashMap<>());
      all.addAll(outputVariables);
      for (OutputArrayAnnotation oa : outputArray) {
        Collections.addAll(all, oa.getArray());
      }
      outputSet = all;
      outputSetVariables = outputVariables.size();
      outputSetArrays = outputArray.size();
    }
    return outputSet.contains(v);
  }

  // the output variables and the variables of the output arrays, for isOutput, built from the
  // lists when they have grown since
  private Set<Var> outputSet;

  private int outputSetVariables;

  private int outputSetArrays;

  /**
   * It adds an output array annotation.
   *
   * @param v the output array annotation being added.
   */
  public void addOutArray(OutputArrayAnnotation v) {
    outputArray.add(v);
  }

  /**
   * Records a variable named by a defines_var annotation.
   *
   * @param v the defined variable
   */
  public void addDefinedVar(Var v) {
    definedVariables.add(v);
  }

  /**
   * Records a defined Boolean that is a value literal of an integer variable, the b of b &lt;-&gt;
   * x = c or b &lt;-&gt; x != c (int_eq_reif, int_ne_reif): branching on it is branching on x.
   *
   * @param v the defined Boolean, recorded as defined too
   * @param x the variable whose value it tells
   */
  public void addValueLiteral(Var v, Var x) {
    valueLiterals.add(v);
    valueLiteralVariables.add(x);
  }

  /**
   * The defined variables that the default search of free search branches on last. The b of a
   * half-reified b -&gt; c (int_lin_ne_imp and the other *_imp) is named defined, but c does not
   * fix it: on XCSP 2023 WordDesign1 (words 0..3, Hamming distance at least 4 by the sum of b -&gt;
   * x[i] != y[i]) every b is such a variable, and branching on the 1,200 letters alone found no
   * solution of words-065/075/085 in 600 s, where dom/wdeg over the b took 23-32 s. Under a search
   * annotation, which names the decisions, they stay last: the b of MiniZinc Challenge 2026
   * atp-stage2 (42,000 int_eq_imp and int_lin_eq_imp) are value choices of the annotated variables,
   * and branched with them instance9-stage2 ended at 284 and 311 million at 240 s (two seeds)
   * instead of 264 and 268 million.
   *
   * <p>A value literal b &lt;-&gt; x = c or b &lt;-&gt; x != c is not left last either, with or
   * without a search annotation: branching on it splits the domain of x, a decision on the
   * variables of the first part rather than on a consequence of them. MiniZinc Challenge 2012 amaze
   * defines all 920 of its Booleans so (the cells of the path, b &lt;-&gt; x = 1 and b &lt;-&gt; x
   * != 0), and free search without learning on the 80 cell numbers alone took 250,000 nodes and 4.5
   * s on 2012-03-29 where it took 4,000 nodes and 0.9 s with the literals.
   *
   * <p>Only the literals of a variable of more than two values with two or more literals are such
   * decisions. A literal of a 0/1 variable is that variable or its negation: XCSP 2023 Slant (800
   * literals b &lt;-&gt; i = 0 and b &lt;-&gt; i = 1 of the 400 integers i = bool2int(e) of its
   * cells) took 28-87 s on Slant-07 with them last and gave no answer in 240 s with them first. A
   * lone literal of a variable marks one of its values and splits it no better than the variable
   * itself: on XCSP 2024 RotatingWorkforce2-100-00 (700 literals x = 0, one for each shift
   * variable) the search took 74 s with them first and 12 s with them last. The 80 cells of amaze
   * 2012-03-29 have 224 of its 236 literals, two to seven each.
   *
   * @return the variables
   */
  public List<Var> definedLastVariables() {
    List<Var> literals = VALUE_LITERALS_FIRST ? firstValueLiterals() : List.of();
    boolean values = !literals.isEmpty();
    if ((searchAnnotated || halfDefinedVariables.isEmpty()) && !values) {
      return definedVariables;
    }
    Set<Var> half = Collections.newSetFromMap(new IdentityHashMap<>());
    if (!searchAnnotated) {
      half.addAll(halfDefinedVariables);
    }
    if (values) {
      half.addAll(literals);
    }
    List<Var> vars = new ArrayList<>();
    for (Var v : definedVariables) {
      if (!half.contains(v)) {
        vars.add(v);
      }
    }
    return vars;
  }

  // the value literals that free search branches on with the variables of the first part: those
  // of a variable of more than two values with at least two literals
  private List<Var> firstValueLiterals() {
    if (valueLiterals.isEmpty()) {
      return List.of();
    }
    Map<Var, Integer> count = new IdentityHashMap<>();
    for (Var x : valueLiteralVariables) {
      count.merge(x, 1, Integer::sum);
    }
    List<Var> literals = new ArrayList<>();
    for (int i = 0; i < valueLiterals.size(); i++) {
      Var x = valueLiteralVariables.get(i);
      if (x.getSize() > 2 && count.get(x) >= 2) {
        literals.add(valueLiterals.get(i));
      }
    }
    return literals;
  }

  /**
   * Records the other variables of the constraint whose defines_var annotation names a variable:
   * they fix its value. Kept for -a and -n N only, which tell solutions apart by their output.
   *
   * @param v the defined variable
   * @param by the other variables of the constraint
   */
  public void addDefinition(Var v, Var[] by) {
    if (definitions == null) {
      definitions = new IdentityHashMap<>();
    }
    definitions.put(v, by);
  }

  /**
   * The variables that an identifier of a constraint argument names: a variable, or the variables
   * of an array; none for a parameter.
   *
   * @param ident the identifier
   * @return the variables
   */
  public Var[] namedVariables(String ident) {
    IntVar x = variableTable.get(ident);
    if (x != null) {
      return new Var[] {x};
    }
    Var[] a = variableArrayTable.get(ident);
    if (a == null) {
      a = variableFloatArrayTable.get(ident);
    }
    if (a == null) {
      a = setVariableArrayTable.get(ident);
    }
    if (a != null) {
      return a.clone();
    }
    Var v = variableFloatTable.get(ident);
    if (v == null) {
      v = setVariableTable.get(ident);
    }
    return v == null ? new Var[0] : new Var[] {v};
  }

  /**
   * Records a variable named by the defines_var annotation of a half-reified constraint (MiniZinc
   * *_imp, b -&gt; c): it is recorded as defined, but the other variables do not fix it.
   *
   * @param v the variable
   */
  public void addHalfDefinedVar(Var v) {
    definedVariables.add(v);
    halfDefinedVariables.add(v);
  }

  /**
   * Tells whether the solve item carries a search annotation. It is known before the constraints
   * are posted.
   *
   * @return true when the model names a search
   */
  public boolean isSearchAnnotated() {
    return searchAnnotated;
  }

  /**
   * Records a float variable that MiniZinc introduced (var_is_introduced or is_defined_var).
   *
   * @param v the introduced float variable
   */
  public void addIntroducedFloatVar(Var v) {
    introducedFloatVariables.add(v);
  }

  /**
   * Returns the float variables that MiniZinc introduced (var_is_introduced or is_defined_var).
   *
   * @return the introduced float variables
   */
  public List<Var> introducedFloatVariables() {
    return introducedFloatVariables;
  }

  /**
   * Records a float variable that the constraint of its defines_var annotation computes from the
   * other arguments.
   *
   * @param v the defined float variable
   * @param arguments the float variables it is computed from
   */
  public void addFunctionalFloatVar(Var v, Var[] arguments) {
    functionalFloatVariables.add(v);
    functionalFloatArguments.put(v, arguments);
  }

  /**
   * Returns the float variables that the constraint of a functionally defined float variable
   * computes it from.
   *
   * @param v a variable of {@link #functionalFloatVariables()}
   * @return its arguments, or null for another variable
   */
  public Var[] functionalFloatArguments(Var v) {
    return functionalFloatArguments.get(v);
  }

  /**
   * The value of the system property org.jacop.fz.splitComputedFloats: "leaf" (also when it is not
   * set, and for "true"), "false" or "solution", and null for any other value.
   *
   * @return the mode of the completion search for the floats MiniZinc introduced
   */
  public static String splitComputedFloatsMode() {
    String value = System.getProperty("org.jacop.fz.splitComputedFloats", "leaf");
    return switch (value) {
      case "false" -> "false";
      case "leaf", "true" -> "leaf";
      case "solution" -> "solution";
      default -> null;
    };
  }

  /**
   * Returns the float variables that the constraints of their defines_var annotations compute from
   * the other arguments.
   *
   * @return the functionally defined float variables
   */
  public List<Var> functionalFloatVariables() {
    return functionalFloatVariables;
  }

  /**
   * Records a float variable declared without bounds (var float): its domain is JaCoP's float
   * range, whose ends are no bound of the model.
   *
   * @param v the float variable declared without bounds
   */
  void addUnboundedFloatVar(FloatVar v) {
    unboundedFloatVariables.add(v);
  }

  /**
   * Returns the float variables declared without bounds (var float), whose domains JaCoP caps at
   * its float range.
   *
   * @return the float variables declared without bounds
   */
  public List<FloatVar> unboundedFloatVariables() {
    return unboundedFloatVariables;
  }

  /**
   * Records the block sum of a linear constraint split for lazy clause generation. It is also a
   * defined variable.
   *
   * @param v the block sum
   */
  public void addSplitSum(IntVar v) {
    splitSums.add(v);
    definedVariables.add(v);
  }

  /**
   * Records the block count of a long count split for lazy clause generation. It is a defined
   * variable but, unlike a block sum, not substituted in the linear relaxation, which has no linear
   * definition of it: the relaxation keeps it as a column with the value rows of its block.
   *
   * @param v the block count
   */
  public void addSplitCount(IntVar v) {
    splitCounts.add(v);
    definedVariables.add(v);
  }

  /**
   * Returns the block counts of the long counts split for lazy clause generation.
   *
   * @return the block counts
   */
  public List<IntVar> splitCounts() {
    return splitCounts;
  }

  /**
   * Returns the block sums of the linear constraints split for lazy clause generation, which the
   * linear relaxation replaces by their blocks.
   *
   * @return the block sums
   */
  public List<IntVar> splitSums() {
    return splitSums;
  }

  /**
   * Records a row that linear overlap factoring reduced to a multiple of one sub-sum variable.
   *
   * @param f the row, over the sub-sum variable
   */
  public void addOverlapUnitRow(LinearForm f) {
    overlapUnitRows.add(f);
  }

  /**
   * Returns the rows that linear overlap factoring reduced to a multiple of one sub-sum variable,
   * which the store holds as bounds of that variable; the linear relaxation substitutes the sum
   * back and has the rows of the model.
   *
   * @return the rows
   */
  public List<LinearForm> overlapUnitRows() {
    return overlapUnitRows;
  }

  /**
   * Records that the linear rows of the model were set rows over 0/1 variables before linear
   * overlap factoring rewrote them, apart from rows defining the given integer variables.
   *
   * @param defined the integer variables that rows define, such as the objective of a set cover
   */
  public void setOverlapSetRows(List<IntVar> defined) {
    overlapSetRows = true;
    overlapSetRowsDefined.addAll(defined);
  }

  /**
   * Tells whether the linear rows of the model were set rows over 0/1 variables before linear
   * overlap factoring rewrote them, apart from a row defining the objective.
   *
   * @param objective the variable minimized or maximized
   * @return whether the model's linear rows were set rows before the factoring
   */
  public boolean overlapSetRows(IntVar objective) {
    return overlapSetRows && overlapSetRowsDefined.stream().allMatch(v -> v == objective);
  }

  /**
   * Records a table over distinct variables for the clique rows of the linear relaxation.
   *
   * @param x the variables
   * @param tuples the allowed tuples
   */
  public void addTable(IntVar[] x, int[][] tuples) {
    tables.add(new TableCliques.Table(x, tuples));
  }

  /**
   * Records vehicle routes of the model, not imposed, for the route neighbourhoods of large
   * neighbourhood search.
   *
   * @param routes the routes
   */
  public void addLnsRoutes(Routes routes) {
    lnsRoutes.add(routes);
  }

  /**
   * Returns the vehicle routes recorded for large neighbourhood search.
   *
   * @return the routes
   */
  public List<Routes> lnsRoutes() {
    return lnsRoutes;
  }

  /**
   * Records an all-different list of successors (every variable may point to itself), not imposed
   * as a circuit, for the route neighbourhoods of large neighbourhood search.
   *
   * @param successors the successors, numbered from 1
   */
  public void addLnsSuccessors(IntVar[] successors) {
    lnsSuccessors.add(successors);
  }

  /**
   * Returns the successor lists recorded for large neighbourhood search.
   *
   * @return the successor lists
   */
  public List<IntVar[]> lnsSuccessors() {
    return lnsSuccessors;
  }

  /**
   * Adds variables that a detector created for redundant constraints and that follow from the
   * variables of the model, so that the search of lazy clause generation branches on them last.
   *
   * @param vs the variables.
   */
  public void addAuxiliaryVariables(Collection<? extends Var> vs) {
    auxiliaryVariables.addAll(vs);
  }

  /**
   * Returns the tables of the model recorded for the clique rows of the linear relaxation.
   *
   * @return the tables
   */
  public List<TableCliques.Table> tables() {
    return tables;
  }

  /**
   * It adds a search variable.
   *
   * @param v the search variable being added.
   */
  public void addSearchVar(Var v) {
    defaultSearchVariables.add(v);
  }

  /**
   * It adds variables that the search labels before any other, whatever the search annotation.
   *
   * @param vars the variables.
   */
  public void searchFirst(List<? extends Var> vars) {
    searchFirst.addAll(vars);
  }

  /**
   * The variables that the search labels before any other.
   *
   * @return the variables, in order.
   */
  public List<Var> searchFirst() {
    return searchFirst;
  }

  /**
   * It adds a search variable.
   *
   * @param v the search variable being added.
   */
  public void addSearchFloatVar(Var v) {
    defaultSearchFloatVariables.add(v);
  }

  /**
   * It adds a search array.
   *
   * @param v the search array being added.
   */
  public void addSearchArray(Var[] v) {
    defaultSearchArrays.add(v);
  }

  /**
   * It adds a search array.
   *
   * @param v the search array being added.
   */
  public void addSearchFloatArray(Var[] v) {
    defaultSearchFloatArrays.add(v);
  }

  /**
   * It adds a search set variable.
   *
   * @param v the set search variable being added.
   */
  public void addSearchSetVar(Var v) {
    defaultSearchSetVariables.add(v);
  }

  /**
   * It adds an array of search set variables.
   *
   * @param v array of set variables being added
   */
  public void addSearchSetArray(Var[] v) {
    defaultSearchSetArrays.add(v);
  }

  /**
   * Sets the number of all variable types.
   *
   * @param nb the number of boolean variables
   * @param ns the number of set variables
   * @param nf the number of float variables
   */
  public void setNumberOfAllVariables(int nb, int ns, int nf) {
    numberBoolVariables = nb;
    numberSetVariables = ns;
    numberFloatVariables = nf;
  }

  /**
   * Returns the number of boolean variables.
   *
   * @return the number of boolean variables
   */
  public int getNumberBoolVariables() {
    return numberBoolVariables;
  }

  /**
   * Sets the number of boolean variables.
   *
   * @param n the number of boolean variables
   */
  public void setNumberBoolVariables(int n) {
    numberBoolVariables = n;
  }

  /**
   * Returns the number of float variables.
   *
   * @return the number of float variables
   */
  public int getNumberFloatVariables() {
    return numberFloatVariables;
  }

  /**
   * Sets the number of float variables.
   *
   * @param n the number of float variables
   */
  public void setNumberFloatVariables(int n) {
    numberFloatVariables = n;
  }

  /**
   * Returns the number of set variables.
   *
   * @return the number of set variables
   */
  public int getNumberSetVariables() {
    return numberSetVariables;
  }

  /**
   * Sets the number of set variables.
   *
   * @param n the number of set variables
   */
  public void setNumberSetVariables(int n) {
    numberSetVariables = n;
  }

  // StringBuilder to be used instead of normal string additions.

  /** {@inheritDoc} */
  @SuppressWarnings("unchecked")
  @Override
  public String toString() {

    Map[] dictionary = {
      intTable, // 0
      intArrayTable, // 1
      setTable, // 2
      setArrayTable, // 3
      variableTable, // 4
      variableArrayTable, // 5
      setVariableTable, // 6
      setVariableArrayTable, // 7
      floatArrayTable, // 8
      floatTable, // 9
      variableFloatTable, // 10
      variableFloatArrayTable, // 11
      constantTable, // 12
      aliasTable // 13
    };

    int indexIntArray = 1;
    int indexSetArray = 3;
    int indexVariableArray = 5;
    int indexSetVariableArray = 7;
    int indexFloatArray = 8;
    int indexFloatVariableArray = 11;
    int indexConstantTable = 12;

    String[] tableNames = {
      "int", // 0
      "int arrays", // 1
      "set", // 2
      "set arrays", // 3
      "IntVar", // 4
      "IntVar Arrays", // 5
      "SetVar", // 6
      "SetVar arrays", // 7
      "float arrays", // 8
      "float", // 9
      "FloatVar", // 10
      "FloatVar arrays", // 11
      "Constant table", // 12
      "Alias table" // 13
    };

    StringBuilder s = new StringBuilder();
    for (int i = 0; i < dictionary.length; i++) {
      if (i == indexIntArray) {
        appendIntArrayTable(s, dictionary[i], tableNames[i]);
      } else if (i == indexFloatArray) {
        appendFloatArrayTable(s, dictionary[i], tableNames[i]);
      } else if (i == indexSetArray) {
        appendSetArrayTable(s, dictionary[i], tableNames[i]);
      } else if (i == indexVariableArray
          || i == indexFloatVariableArray
          || i == indexSetVariableArray) {
        appendVariableArrayTable(s, dictionary[i], tableNames[i]);
      } else if (i == indexConstantTable) {
        appendConstantTable(s, dictionary[i], tableNames[i]);
      } else {
        s.append(tableNames[i]).append(" (").append(dictionary[i].size()).append(")\n");
        s.append(dictionary[i]).append("\n");
      }
    }

    s.append("Output variables = ").append(outputVariables).append("\n");
    s.append("Output arrays = [");
    for (OutputArrayAnnotation a : outputArray) {
      s.append(a);
      s.append(", ");
    }
    s.append("]\n");
    s.append("Search int variables = ").append(defaultSearchVariables).append("\n");
    s.append("Search int variable arrays = [");
    for (Var[] a : defaultSearchArrays) {
      s.append(Arrays.asList(a));
      s.append(", ");
    }
    s.append("]\n");
    s.append("Search float variables = ").append(defaultSearchFloatVariables).append("\n");
    s.append("Search float variables arrays = [");
    for (Var[] a : defaultSearchFloatArrays) {
      s.append(Arrays.asList(a));
      s.append(", ");
    }
    s.append("]\n");
    s.append("Search set variables = ").append(defaultSearchSetVariables).append("\n");
    s.append("Search set arrays = [");
    for (Var[] a : defaultSearchSetArrays) {
      s.append(Arrays.asList(a));
      s.append(", ");
    }
    s.append("]\n");
    return s.toString();
  }

  @SuppressWarnings("unchecked")
  private void appendIntArrayTable(StringBuilder s, Map map, String tableName) {
    s.append(tableName).append("\n");
    s.append("{");
    Set<String> keys = map.keySet();
    for (String k : keys) {
      int[] a = (int[]) map.get(k);
      s.append(k).append("=[");
      for (int j = 0; j < a.length; j++) {
        s.append(a[j]);
        if (j < a.length - 1) {
          s.append(", ");
        }
      }
      s.append("], ");
    }
    s.append("}\n");
  }

  @SuppressWarnings("unchecked")
  private void appendFloatArrayTable(StringBuilder s, Map map, String tableName) {
    s.append(tableName).append("\n");
    s.append("{");
    Set<String> keys = map.keySet();
    for (String k : keys) {
      double[] a = (double[]) map.get(k);
      s.append(k).append("=[");
      for (int j = 0; j < a.length; j++) {
        s.append(a[j]);
        if (j < a.length - 1) {
          s.append(", ");
        }
      }
      s.append("], ");
    }
    s.append("}\n");
  }

  @SuppressWarnings("unchecked")
  private void appendSetArrayTable(StringBuilder s, Map map, String tableName) {
    s.append(tableName).append("\n");
    s.append("{");
    Set<String> keys = map.keySet();
    for (String k : keys) {
      s.append(k).append("=");
      IntDomain[] a = (IntDomain[]) map.get(k);
      s.append(Arrays.asList(a));
      s.append(", ");
    }
    s.append("}\n");
  }

  @SuppressWarnings("unchecked")
  private void appendVariableArrayTable(StringBuilder s, Map map, String tableName) {
    s.append(tableName).append("\n");
    s.append("{");
    Set<String> keys = map.keySet();
    for (String k : keys) {
      Var[] a = (Var[]) map.get(k);
      s.append(k).append("=");
      s.append(Arrays.asList(a));
      s.append(", ");
    }
    s.append("}\n");
  }

  @SuppressWarnings("unchecked")
  private void appendConstantTable(StringBuilder s, Map map, String tableName) {
    s.append(tableName).append("\n");
    s.append("{");
    Set<Integer> keys = map.keySet();
    for (Integer k : keys) {
      Var a = (Var) map.get(k);
      s.append(a);
      s.append(", ");
    }
    s.append("}\n");
  }

  /**
   * The variables named in the solve item of a parsed model: the objective and the variables of its
   * annotations, the elements of named arrays included.
   *
   * @param astTree the root of the parsed model.
   * @return the variables, compared by identity.
   */
  public Set<IntVar> solveItemVariables(SimpleNode astTree) {
    Set<IntVar> vars = Collections.newSetFromMap(new IdentityHashMap<>());
    for (int i = 0; i < astTree.jjtGetNumChildren(); i++) {
      SimpleNode node = (SimpleNode) astTree.jjtGetChild(i);
      if (node.getId() == ParserTreeConstants.JJTMODELEND) {
        namedVariables(node, vars);
      }
    }
    return vars;
  }

  private void namedVariables(Node node, Set<IntVar> vars) {
    String ident =
        switch (node) {
          case ASTScalarFlatExpr e -> e.getIdent();
          case ASTVariableExpr e -> e.getIdent();
          case ASTSolveExpr e -> e.getIdent();
          case ASTAnnExpr e -> e.getIdent();
          default -> null;
        };
    if (ident != null) {
      IntVar v = variableTable.get(ident);
      if (v != null) {
        vars.add(v);
      }
      IntVar[] a = variableArrayTable.get(ident);
      if (a != null) {
        Collections.addAll(vars, a);
      }
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      namedVariables(node.jjtGetChild(i), vars);
    }
  }
}
