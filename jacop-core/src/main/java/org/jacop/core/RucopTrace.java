/*
 * RucopTrace.java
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

package org.jacop.core;

import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.lcg.LinearForm;

/**
 * The switches and the output that rucop, the port of JaCoP to Rust (github.com/radsz/rucop),
 * compares its search with: the port prints the same lines, and its golden files hold them, so
 * their format must not change. Everything is off by default. The switches are constants of the
 * running JVM, so the JIT compiler removes the code behind those that are off.
 *
 * <p>The switches are system properties:
 *
 * <ul>
 *   <li>{@code rucop.calls=true}: the calls of consistency() per constraint class, printed at the
 *       end;
 *   <li>{@code rucop.post=true}: a line per constraint imposed;
 *   <li>{@code rucop.trace=true}: a line per call of consistency(), per change that queues
 *       constraints and per entailed constraint; {@code rucop.traceDom=true} adds the domains;
 *   <li>{@code rucop.atoms=true}: a line per atom of the atomic trail, also without learning;
 *   <li>{@code rucop.fs}, {@code rucop.dec}, {@code rucop.lits}, {@code rucop.solves}, {@code
 *       rucop.expl}, {@code rucop.enc}, {@code rucop.dive}, {@code rucop.bptrace}, {@code
 *       rucop.lpTrace}, {@code rucop.hints}, {@code rucop.slowTrace}, {@code rucop.engine}, {@code
 *       rucop.impactTies}: the steps of free search, the decisions and conflicts of the SAT solver,
 *       its literals, its solves, the explanations, the encodings as clauses, the dives over float
 *       variables, the bins of a bin packing, the rows and solves of the linear relaxation, the
 *       hints of local search, the checks for slow learning, the engine that each layered graph
 *       chooses after its probe, and the variables ranked by {@code jacop.lcg.impactTies};
 *   <li>{@code rucop.lcgStats=true}: the counters of the LCG solver after each of its searches;
 *       {@code rucop.lcgPlain=true}: that solver alone, without the layers of the FlatZinc front
 *       end around it; {@code rucop.lcgConflicts=N}: with either, a stop after N conflicts;
 *   <li>{@code rucop.census=true}: the number of constraints imposed per class, with the classes of
 *       the constraints inside them, printed after the root steps, where the run ends;
 *   <li>{@code rucop.replayOnly=true}: every explanation by a replay on a copy of the constraint;
 *   <li>{@code rucop.nodesOut=N}: a limit of N nodes for every depth-first search;
 *   <li>{@code rucop.storeOrder=true}: the variables of a store in the order of their indices, then
 *       the Boolean ones by name, wherever they are otherwise read in the order of their creation.
 * </ul>
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class RucopTrace {

  /** Whether the calls of consistency() are counted per class ({@code rucop.calls}). */
  public static final boolean CALLS = Boolean.getBoolean("rucop.calls");

  /** Whether imposed constraints are printed ({@code rucop.post}). */
  public static final boolean POST = Boolean.getBoolean("rucop.post");

  /** Whether the constraints imposed are counted ({@code rucop.census}). */
  public static final boolean CENSUS = Boolean.getBoolean("rucop.census");

  /** Whether propagation is printed ({@code rucop.trace}). */
  public static final boolean TRACE = Boolean.getBoolean("rucop.trace");

  /** Whether the lines of changes show the domain ({@code rucop.traceDom}). */
  public static final boolean TRACE_DOMAINS = Boolean.getBoolean("rucop.traceDom");

  /** Whether the atoms of the atomic trail are printed ({@code rucop.atoms}). */
  public static final boolean ATOMS = Boolean.getBoolean("rucop.atoms");

  /** Whether the steps of free search are printed ({@code rucop.fs}). */
  public static final boolean FREE_SEARCH = Boolean.getBoolean("rucop.fs");

  /** Whether decisions and learnt clauses are printed ({@code rucop.dec}). */
  public static final boolean DECISIONS = Boolean.getBoolean("rucop.dec");

  /** Whether the literals made for atoms are printed ({@code rucop.lits}). */
  public static final boolean LITERALS = Boolean.getBoolean("rucop.lits");

  /** Whether the calls of the SAT solver are printed ({@code rucop.solves}). */
  public static final boolean SOLVES = Boolean.getBoolean("rucop.solves");

  /** Whether the explanations are printed ({@code rucop.expl}). */
  public static final boolean EXPLANATIONS = Boolean.getBoolean("rucop.expl");

  /** Whether the encodings of constraints as clauses are printed ({@code rucop.enc}). */
  public static final boolean ENCODINGS = Boolean.getBoolean("rucop.enc");

  /** Whether the dives over float variables are printed ({@code rucop.dive}). */
  public static final boolean DIVES = Boolean.getBoolean("rucop.dive");

  /** Whether the bins of each call of a bin packing are printed ({@code rucop.bptrace}). */
  public static final boolean BINPACKING = Boolean.getBoolean("rucop.bptrace");

  /** Whether the rows and solves of the linear relaxation are printed ({@code rucop.lpTrace}). */
  public static final boolean LP = Boolean.getBoolean("rucop.lpTrace");

  /** Whether the hints of local search are printed ({@code rucop.hints}). */
  public static final boolean HINTS = Boolean.getBoolean("rucop.hints");

  /** Whether the checks for slow learning are printed ({@code rucop.slowTrace}). */
  public static final boolean SLOW_LCG = Boolean.getBoolean("rucop.slowTrace");

  /** Whether the engine that a layered graph chooses is printed ({@code rucop.engine}). */
  public static final boolean ENGINES = Boolean.getBoolean("rucop.engine");

  /** Whether the ranking of the variables by impact is printed ({@code rucop.impactTies}). */
  public static final boolean IMPACT_TIES = Boolean.getBoolean("rucop.impactTies");

  /** Whether the counters of the LCG solver are printed ({@code rucop.lcgStats}). */
  public static final boolean LCG_STATISTICS = Boolean.getBoolean("rucop.lcgStats");

  /** Whether the LCG solver runs alone ({@code rucop.lcgPlain}). */
  public static final boolean LCG_PLAIN = Boolean.getBoolean("rucop.lcgPlain");

  /** The conflicts after which the LCG solver stops ({@code rucop.lcgConflicts}). */
  public static final long LCG_CONFLICTS = Long.getLong("rucop.lcgConflicts", Long.MAX_VALUE);

  /** Whether every explanation is a replay ({@code rucop.replayOnly}). */
  public static final boolean REPLAY_ONLY = Boolean.getBoolean("rucop.replayOnly");

  /** The node limit of every depth-first search, 0 for none ({@code rucop.nodesOut}). */
  public static final long NODES_OUT = Long.getLong("rucop.nodesOut", 0L);

  /** Whether variables are read by index and name ({@code rucop.storeOrder}). */
  public static final boolean STORE_ORDER = Boolean.getBoolean("rucop.storeOrder");

  // the calls per class, and for an all different in bit mode those of its cheap part alone
  private static final Map<String, long[]> CALL_COUNTS = new TreeMap<>();
  private static final Map<String, long[]> CHEAP_COUNTS = new TreeMap<>();
  private static final Map<String, long[]> CENSUS_COUNTS = new TreeMap<>();

  static {
    if (CALLS) {
      Runtime.getRuntime().addShutdownHook(new Thread(RucopTrace::printCalls));
    }
  }

  private RucopTrace() {}

  /**
   * Prints a line of the trace.
   *
   * @param line the line.
   */
  public static void line(String line) {
    IO.println(line);
  }

  private static void printCalls() {
    synchronized (CALL_COUNTS) {
      CALL_COUNTS.forEach((name, n) -> line("%% rucop_calls " + name + "=" + n[0]));
    }
  }

  /**
   * Returns the calls of consistency() counted for a class ({@link #CALLS}).
   *
   * @param name the simple name of the class.
   * @return the number of calls.
   */
  public static long calls(String name) {
    return count(CALL_COUNTS, name);
  }

  /**
   * Returns the calls counted by {@link #cheapCall} for a class.
   *
   * @param name the simple name of the class.
   * @return the number of calls.
   */
  public static long cheapCalls(String name) {
    return count(CHEAP_COUNTS, name);
  }

  private static long count(Map<String, long[]> counts, String name) {
    synchronized (CALL_COUNTS) {
      long[] n = counts.get(name);
      return n == null ? 0 : n[0];
    }
  }

  private static void add(Map<String, long[]> counts, String name) {
    synchronized (CALL_COUNTS) {
      counts.computeIfAbsent(name, k -> new long[1])[0]++;
    }
  }

  /**
   * Counts a call that did the cheap part of a constraint's propagation, such as that of the
   * grounded variables of an all different.
   *
   * @param c the constraint.
   */
  public static void cheapCall(Constraint c) {
    add(CHEAP_COUNTS, c.getClass().getSimpleName());
  }

  /** Counts and prints a call of consistency(). */
  static void call(Store store, Constraint c) {
    if (TRACE) {
      line(
          "%% CALL "
              + store.level
              + " "
              + c.getClass().getSimpleName()
              + " #"
              + postIndex(store, c));
    }
    if (CALLS) {
      add(CALL_COUNTS, c.getClass().getSimpleName());
    }
  }

  private static int postIndex(Store store, Constraint c) {
    return store.postIndex.getOrDefault(c, -1);
  }

  /** Numbers and prints a constraint imposed. */
  static void post(Store store, Constraint c) {
    if (CENSUS) {
      add(CENSUS_COUNTS, (store.level > 0 ? "L+:" : "") + nestedName(c, 0));
    }
    if (TRACE) {
      store.postIndex.putIfAbsent(c, store.postIndex.size());
    }
    if (POST) {
      StringBuilder sb = new StringBuilder("%% POST ");
      sb.append(Integer.toHexString(System.identityHashCode(store))).append(' ');
      sb.append(Thread.currentThread().getName()).append(' ').append(store.level).append(' ');
      sb.append(c.getClass().getSimpleName());
      for (Var v : c.arguments()) {
        sb.append(' ').append(v.id());
      }
      line(sb.toString());
    }
  }

  /** Prints the constraints that a change of a variable queues for an event. */
  static void queued(Store store, Var v, Domain domain, int event) {
    StringBuilder sb = new StringBuilder("%% LIST " + v.id() + " " + event + ":");
    Constraint[] attached = domain.modelConstraints[event];
    for (int i = domain.modelConstraintsToEvaluate[event] - 1; i >= 0; i--) {
      sb.append(" #").append(postIndex(store, attached[i]));
    }
    if (TRACE_DOMAINS) {
      sb.append(" | ").append(domain);
    }
    line(sb.toString());
  }

  /**
   * Prints a constraint found entailed.
   *
   * @param store the store.
   * @param c the constraint.
   */
  public static void entailed(Store store, Constraint c) {
    line("%% ENTAIL " + store.level + " #" + postIndex(store, c));
  }

  /**
   * Prints a linear constraint of the relaxation.
   *
   * @param tag what the constraint is.
   * @param f the constraint.
   */
  public static void form(String tag, LinearForm f) {
    StringBuilder sb =
        new StringBuilder("%% " + tag + " rel=" + f.relation() + " c=" + f.c() + " :");
    for (int k = 0; k < f.vars().length; k++) {
      sb.append(' ').append(f.weights()[k]).append('*').append(f.vars()[k].id());
    }
    line(sb.toString());
  }

  /** The variables of a store by index, then those without an index by name. */
  static Collection<Var> inStoreOrder(Store store) {
    List<Var> order = new ArrayList<>();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] != null) {
        order.add(store.vars[i]);
      }
    }
    store.variablesHashMap.values().stream()
        .filter(v -> v.index() < 0)
        .sorted(Comparator.comparing(Var::id))
        .forEach(order::add);
    return Collections.unmodifiableList(order);
  }

  /** Counts a constraint imposed through its decomposition. */
  static void decomposed(DecomposedConstraint<?> c) {
    add(CENSUS_COUNTS, "decomp:" + c.getClass().getSimpleName());
  }

  /** Prints the constraints counted ({@link #CENSUS}) and ends the run. */
  public static void endCensus() {
    CENSUS_COUNTS.forEach((name, n) -> line("CENSUS\t" + name + "\t" + n[0]));
    line("CENSUS_DONE");
    Runtime.getRuntime().halt(0);
  }

  // the class of a constraint, with those of the constraints in its fields in brackets
  private static String nestedName(Constraint c, int depth) {
    String name = c.getClass().getName();
    name = name.substring(name.lastIndexOf('.') + 1);
    if (depth > 3) {
      return name;
    }
    Set<String> nested = new TreeSet<>();
    for (Class<?> k = c.getClass(); k != Object.class; k = k.getSuperclass()) {
      for (Field f : k.getDeclaredFields()) {
        Class<?> type = f.getType().isArray() ? f.getType().getComponentType() : f.getType();
        if (!Modifier.isStatic(f.getModifiers()) && Constraint.class.isAssignableFrom(type)) {
          for (Constraint inner : value(f, c)) {
            nested.add(nestedName(inner, depth + 1));
          }
        }
      }
    }
    return nested.isEmpty() ? name : name + "(" + String.join(",", nested) + ")";
  }

  private static List<Constraint> value(Field f, Constraint c) {
    try {
      f.setAccessible(true);
      Object v = f.get(c);
      Constraint[] all = v instanceof Constraint one ? new Constraint[] {one} : (Constraint[]) v;
      return all == null ? List.of() : Arrays.stream(all).filter(Objects::nonNull).toList();
    } catch (IllegalAccessException e) {
      throw new IllegalStateException(e);
    }
  }
}
