/*
 * GlobalWakeUpTest.java
 * <p>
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

package org.jacop;

import static org.assertj.core.api.Assertions.assertThat;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import org.jacop.ConsistencyChecker.Case;
import org.jacop.ConsistencyChecker.Model;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.DifferenceCycles;
import org.jacop.constraints.cumulative.EnergyPrecedence;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

/**
 * Checks the global constraints of {@link ConsistencyChecker#cases()} for missed wake-up events and
 * for state that backtracking does not restore, in a way that holds for propagators that do not
 * reach their own fixpoint by design.
 *
 * <p>Each instance is posted in a store and explored by random dives of decisions. At every node
 * the constraint is run again by hand at a new level: every variable of the store but the 0/1 ones
 * is reported changed with a bound event, the constraint's consistency is called and the store
 * propagates, until nothing changes ("re-run"). The same instance, built again from its seed in a
 * fresh store over the current domains and run to its fixpoint the same way, may prune more only
 * when the constraint missed a change or keeps a state that no longer matches the domains
 * ("missed"). After each dive the search backtracks to an earlier node, where the domains must be
 * the ones seen there before, the re-run must prune as before ("stale") and the decision taken from
 * the node before must propagate as before ("replay"). Every node is also checked against the
 * relation by brute force: no solution may be removed, by the propagation or by the re-run, and a
 * fixed assignment must be a solution.
 *
 * <p>Wrong pruning, exceptions and domains that backtracking does not restore fail every case. The
 * counts of nodes where the fresh store prunes more than the re-run, or a backtracked node
 * propagates differently, must be zero, except for the cases of {@link #HISTORY_DEPENDENT}, whose
 * pruning depends on more than the domains by design; with {@code consistency.repeated=true} only
 * soundness is checked.
 *
 * <p>Random instances per case: {@code globalwakeup.instances} (default 200); {@code
 * globalwakeup.cases} selects cases by parts of their names; {@code globalwakeup.report=true}
 * prints a line per case with a first example of each count.
 */
class GlobalWakeUpTest {

  private static final int INSTANCES = Integer.getInteger("globalwakeup.instances", 200);

  private static final String CASES = System.getProperty("globalwakeup.cases", "");

  private static final boolean REPORT = Boolean.getBoolean("globalwakeup.report");

  private static final int DIVES = 4;

  private static final int DEPTH = 12;

  private static final int ROUNDS = 10;

  /** Boxes above this are not enumerated by the brute force. */
  private static final long MAX_BOX = 50_000;

  /** What the dives found for one case. */
  static final class Tally {
    final String name;
    int instances;
    int rejected;
    int nodes;

    /** Nodes where the re-run pruned more than the propagation that reached the node. */
    int rerunPrunes;

    String rerunExample;

    /** Nodes where a fresh store pruned more than the re-run incremental constraint. */
    int missed;

    String missedExample;

    /** Backtracked nodes whose domains or re-run differ from the first visit. */
    int stale;

    String staleExample;

    /** Decisions taken again from a backtracked node that propagate differently. */
    int replayDiffers;

    String replayExample;

    final List<String> errors = new ArrayList<>();

    Tally(String name) {
      this.name = name;
    }

    @Override
    public String toString() {
      StringBuilder b = new StringBuilder();
      b.append(
          String.format(
              "%-28s inst %5d nodes %7d rerun+ %6d missed %5d stale %4d replay %4d errors %d",
              name, instances, nodes, rerunPrunes, missed, stale, replayDiffers, errors.size()));
      if (rejected > 0) {
        b.append(" rejected ").append(rejected);
      }
      if (rerunExample != null) {
        b.append("\n    re-run prunes, e.g. ").append(rerunExample);
      }
      if (missedExample != null) {
        b.append("\n    missed, e.g. ").append(missedExample);
      }
      if (staleExample != null) {
        b.append("\n    stale, e.g. ").append(staleExample);
      }
      if (replayExample != null) {
        b.append("\n    replay differs, e.g. ").append(replayExample);
      }
      errors.forEach(e -> b.append("\n    ERROR ").append(e));
      return b.toString();
    }
  }

  /** One node of a dive: the domains reached and what the re-run gave there. */
  private record Node(String domains, String rerun, String path) {}

  static Tally check(Case c, int instances, long seed) {
    Tally tally = new Tally(c.name());
    for (int run = 0; run < instances && tally.errors.size() < 3; run++) {
      long instanceSeed = seed * 1_000_003L + run;
      Store store = new Store();
      Model m;
      try {
        m = ConsistencyChecker.generate(c, store, new Random(instanceSeed));
        if (ConsistencyChecker.REPEATED && !m.repeats()) {
          continue;
        }
        m.post(store);
      } catch (IllegalArgumentException _) {
        tally.rejected++;
        continue;
      } catch (RuntimeException e) {
        tally.errors.add(c.name() + " seed " + instanceSeed + " impose threw " + e);
        continue;
      }
      tally.instances++;
      Random random = new Random(~instanceSeed);
      String instance = c.name() + " seed " + instanceSeed;
      IntVar[] vars = m.vars();
      List<int[]> before = solutions(m);
      String path = "";
      boolean consistent = propagate(store, tally, instance);
      List<Node> nodes = new ArrayList<>();
      int root = store.level;
      if (!checkNode(tally, c, m, store, before, consistent, instance, instanceSeed, nodes, path)) {
        continue;
      }
      Decision[] child = new Decision[DEPTH + 1];
      String[] childResult = new String[DEPTH + 1];
      Decision replay = null;
      for (int dive = 0; dive < DIVES && tally.errors.size() < 3; dive++) {
        while (store.level - root < DEPTH) {
          List<IntVar> free = Arrays.stream(vars).filter(v -> !v.singleton()).distinct().toList();
          if (free.isEmpty()) {
            break;
          }
          int k = nodes.size() - 1;
          Decision d = replay != null ? replay : decide(free, random);
          store.setLevel(store.level + 1);
          path = nodes.get(k).path + " " + d;
          d.apply(store);
          before = solutions(m);
          consistent = propagate(store, tally, instance + path);
          String result = consistent ? domainsOf(vars) : "FAIL";
          if (replay != null && !result.equals(childResult[k])) {
            tally.replayDiffers++;
            if (tally.replayExample == null) {
              tally.replayExample =
                  instance + path + ": first " + childResult[k] + ", again " + result;
            }
          }
          replay = null;
          child[k] = d;
          childResult[k] = result;
          if (!checkNode(
              tally, c, m, store, before, consistent, instance, instanceSeed, nodes, path)) {
            break;
          }
        }
        // back to a random earlier node, which must be as it was
        int depth = random.nextInt(nodes.size());
        while (store.level > root + depth) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
        while (nodes.size() > depth + 1) {
          nodes.remove(nodes.size() - 1);
        }
        Node node = nodes.get(depth);
        String domains = domainsOf(vars);
        if (!domains.equals(node.domains)) {
          tally.errors.add(
              String.format(
                  "%s%s, back from%s: domains %s restored as %s",
                  instance, node.path, path, node.domains, domains));
          break;
        }
        // the next dive takes the decision taken from this node before, which must propagate the
        // same
        replay = child[depth];
        String rerun =
            rerun(store, m, tally, instance + node.path, null, new IntDomain[vars.length]);
        if (!rerun.equals(node.rerun)) {
          tally.stale++;
          if (tally.staleExample == null) {
            tally.staleExample =
                String.format(
                    "%s%s, back from%s at %s: re-run %s then %s",
                    instance, node.path, path, domains, node.rerun, rerun);
          }
        }
      }
    }
    return tally;
  }

  /**
   * Checks a node just propagated and records it; returns whether the dive can go on from it.
   * Errors are wrong pruning, a non-solution accepted, and exceptions.
   */
  private static boolean checkNode(
      Tally tally,
      Case c,
      Model m,
      Store store,
      List<int[]> before,
      boolean consistent,
      String instance,
      long instanceSeed,
      List<Node> nodes,
      String path) {
    IntVar[] vars = m.vars();
    String where = instance + (path.isEmpty() ? " at the root" : ", path" + path);
    if (!consistent) {
      if (before != null && !before.isEmpty()) {
        tally.errors.add(
            where + ": failed, but " + Arrays.toString(before.get(0)) + " is a solution");
      }
      return false;
    }
    tally.nodes++;
    String removed = removedSolution(vars, before);
    if (removed != null) {
      tally.errors.add(where + ": removed solution " + removed);
      return false;
    }
    boolean complete =
        !(m.constraint() instanceof DifferenceCycles || m.constraint() instanceof EnergyPrecedence);
    if (complete && Arrays.stream(vars).allMatch(IntVar::singleton)) {
      int[] t = Arrays.stream(vars).mapToInt(IntVar::value).toArray();
      if (!m.relation().test(t)) {
        tally.errors.add(where + ": accepted the non-solution " + Arrays.toString(t));
        return false;
      }
    }
    String domains = domainsOf(vars);
    IntDomain[] current =
        Arrays.stream(vars).map(v -> v.dom().cloneLight()).toArray(IntDomain[]::new);
    IntDomain[] rerunDomains = new IntDomain[vars.length];
    String rerun = rerun(store, m, tally, where, before, rerunDomains);
    if (!rerun.equals(domains)) {
      tally.rerunPrunes++;
      if (tally.rerunExample == null) {
        tally.rerunExample = where + " at " + domains + ": re-run " + rerun;
      }
    }
    IntDomain[] freshDomains = new IntDomain[vars.length];
    String fresh = fresh(c, instanceSeed, current, tally, where, freshDomains);
    if (fresh != null && !rerun.equals("ERROR") && !rerun.equals("FAIL")) {
      String missed = missed(fresh, freshDomains, rerunDomains, vars);
      if (missed != null) {
        tally.missed++;
        if (tally.missedExample == null) {
          tally.missedExample =
              where + " at " + domains + ": re-run " + rerun + ", fresh " + missed;
        }
      }
    }
    nodes.add(new Node(domains, rerun, path));
    return true;
  }

  /**
   * Reports every variable of the store as changed at a new level and propagates, until the domains
   * stop changing; returns the domains reached (or FAIL) and undoes the level.
   */
  private static String rerun(
      Store store, Model m, Tally tally, String where, List<int[]> solutions, IntDomain[] reached) {
    IntVar[] vars = m.vars();
    int level = store.level;
    store.setLevel(level + 1);
    String result;
    try {
      result = toFixpoint(store, m, reached);
      String removed =
          result.equals("FAIL")
              ? solutions == null || solutions.isEmpty() ? null : Arrays.toString(solutions.get(0))
              : removedSolution(vars, solutions);
      if (removed != null) {
        tally.errors.add(where + ": the re-run removed solution " + removed + " (" + result + ")");
      }
    } catch (RuntimeException e) {
      tally.errors.add(where + ": re-run threw " + e);
      result = "ERROR";
    }
    store.removeLevel(level + 1);
    store.setLevel(level);
    return result;
  }

  /** Wakes every constraint of the store on all its variables until nothing changes. */
  private static String toFixpoint(Store store, Model m, IntDomain[] reached) {
    IntVar[] vars = m.vars();
    String last = allDomains(store) + domainsOf(vars);
    try {
      for (int round = 0; round < ROUNDS; round++) {
        Set<Var> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        List<Var> all = new ArrayList<>();
        for (int i = 0; i < store.size(); i++) {
          if (store.vars[i] instanceof IntVar && seen.add(store.vars[i])) {
            all.add(store.vars[i]);
          }
        }
        for (IntVar v : vars) {
          if (seen.add(v)) {
            all.add(v);
          }
        }
        for (Var v : all) {
          // a bound event, and none for a 0/1 variable: a ground event or a change of a 0/1
          // variable wakes constraints that count the variables fixed
          if (v.getSize() > 2 || ((IntVar) v).min() < 0 || ((IntVar) v).max() > 1) {
            store.addChanged(v, IntDomain.BOUND, Integer.MIN_VALUE);
          }
        }
        if (!store.consistency()) {
          return "FAIL";
        }
        for (Constraint c : topLevel(m)) {
          if (!c.isEntailed()) {
            c.consistency(store);
          }
        }
        if (!store.consistency()) {
          return "FAIL";
        }
        String now = allDomains(store) + domainsOf(vars);
        if (now.equals(last)) {
          break;
        }
        last = now;
      }
    } catch (FailException _) {
      return "FAIL";
    }
    for (int i = 0; i < vars.length; i++) {
      reached[i] = vars[i].dom().cloneLight();
    }
    return domainsOf(vars);
  }

  private static List<Constraint> topLevel(Model m) {
    if (m.constraint() instanceof Constraint c) {
      return List.of(c);
    }
    List<Constraint> list = new ArrayList<>();
    if (m.constraint() instanceof List<?> cs) {
      for (Object c : cs) {
        list.add((Constraint) c);
      }
    }
    return list;
  }

  private static String allDomains(Store store) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < store.size(); i++) {
      if (store.vars[i] != null) {
        b.append(store.vars[i].dom()).append(';');
      }
    }
    return b.toString();
  }

  /**
   * Builds the instance again from its seed in a fresh store, narrows its variables to the current
   * domains, imposes it and runs it to its fixpoint; returns the domains (or FAIL), or null if the
   * fresh store cannot be built.
   */
  private static String fresh(
      Case c,
      long instanceSeed,
      IntDomain[] current,
      Tally tally,
      String where,
      IntDomain[] reached) {
    Store store = new Store();
    Model m;
    try {
      m = ConsistencyChecker.generate(c, store, new Random(instanceSeed));
    } catch (RuntimeException e) {
      return null;
    }
    IntVar[] vars = m.vars();
    try {
      for (int i = 0; i < vars.length; i++) {
        vars[i].domain.in(store.level, vars[i], current[i]);
      }
    } catch (FailException _) {
      return "FAIL";
    }
    try {
      m.post(store);
      if (!store.consistency()) {
        return "FAIL";
      }
      return toFixpoint(store, m, reached);
    } catch (FailException _) {
      return "FAIL";
    } catch (RuntimeException e) {
      tally.errors.add(where + ": fresh store threw " + e);
      return null;
    }
  }

  /** The values the fresh store removed that the re-run kept, or null if none. */
  private static String missed(
      String fresh, IntDomain[] freshDomains, IntDomain[] rerunDomains, IntVar[] vars) {
    if (fresh.equals("FAIL")) {
      return "FAIL";
    }
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < vars.length; i++) {
      IntDomain gone = rerunDomains[i].subtract(freshDomains[i]);
      if (!gone.isEmpty()) {
        b.append(' ').append(vars[i].id()).append(" loses ").append(gone);
      }
    }
    return b.isEmpty() ? null : b.toString();
  }

  private static boolean propagate(Store store, Tally tally, String where) {
    try {
      return store.consistency();
    } catch (FailException _) {
      return false;
    } catch (RuntimeException e) {
      tally.errors.add(where + ": threw " + e);
      return false;
    }
  }

  /** A decision x = v, x != v, x <= v or x >= v. */
  private record Decision(IntVar x, int kind, int value) {

    void apply(Store store) {
      switch (kind) {
        case 0 -> x.domain.in(store.level, x, value, value);
        case 1 -> x.domain.inComplement(store.level, x, value);
        case 2 -> x.domain.in(store.level, x, x.min(), value);
        default -> x.domain.in(store.level, x, value, x.max());
      }
    }

    @Override
    public String toString() {
      return x.id() + new String[] {"=", "!=", "<=", ">="}[kind] + value;
    }
  }

  /** A random decision that keeps the domain of its variable non-empty. */
  private static Decision decide(List<IntVar> free, Random random) {
    IntVar x = free.get(random.nextInt(free.size()));
    int[] values = IntStream.rangeClosed(x.min(), x.max()).filter(x.domain::contains).toArray();
    int i = random.nextInt(values.length);
    int kind = random.nextInt(4);
    int value =
        switch (kind) {
          case 2 -> values[Math.min(i, values.length - 2)];
          case 3 -> values[Math.max(i, 1)];
          default -> values[i];
        };
    return new Decision(x, kind, value);
  }

  private static String removedSolution(IntVar[] vars, List<int[]> solutions) {
    if (solutions != null) {
      for (int[] s : solutions) {
        if (!inDomains(vars, s)) {
          return Arrays.toString(s);
        }
      }
    }
    return null;
  }

  /** All solutions inside the current domains, or null if the box is too large. */
  private static List<int[]> solutions(Model m) {
    IntVar[] vars = m.vars();
    int n = vars.length;
    int[] first = m.alias();
    long size = 1;
    for (int i = 0; i < n && size <= MAX_BOX; i++) {
      if (first[i] == i) {
        size *= vars[i].getSize();
      }
    }
    if (size > MAX_BOX) {
      return null;
    }
    int[][] values = new int[n][];
    for (int i = 0; i < n; i++) {
      IntVar x = vars[i];
      values[i] = IntStream.rangeClosed(x.min(), x.max()).filter(x.domain::contains).toArray();
    }
    List<int[]> result = new ArrayList<>();
    int[] k = new int[n];
    int[] t = new int[n];
    while (true) {
      for (int i = 0; i < n; i++) {
        t[i] = values[first[i]][k[first[i]]];
      }
      if (m.relation().test(t)) {
        result.add(t.clone());
      }
      int p = 0;
      while (p < n && (first[p] != p || k[p] == values[p].length - 1)) {
        if (first[p] == p) {
          k[p] = 0;
        }
        p++;
      }
      if (p == n) {
        return result;
      }
      k[p]++;
    }
  }

  private static boolean inDomains(IntVar[] vars, int[] t) {
    for (int i = 0; i < vars.length; i++) {
      if (!vars[i].domain.contains(t[i])) {
        return false;
      }
    }
    return true;
  }

  private static String domainsOf(IntVar[] vars) {
    return Arrays.stream(vars)
        .map(v -> v.dom().toString())
        .collect(Collectors.joining(", ", "[", "]"));
  }

  /**
   * The cases whose pruning depends on more than the domains by design, so that a fresh store or a
   * second visit of a node may prune more or less: random or warm-started bounds (dominator roots,
   * assignment duals, Lagrange multipliers, warm schedules), calls skipped by a work budget, and
   * decompositions or reformulations fixed at imposition (frames of Geost objects whose shape was
   * open, cliques of VectorBinpacking, the reparametrised cost network). Only wrong pruning counts
   * for them.
   */
  private static final List<String> HISTORY_DEPENDENT =
      List.of(
          "Geost",
          "PrecedenceCost",
          "Subcircuit",
          "EnergyPrecedence",
          "Knapsack",
          "CostAlldifferent",
          "CircuitCost",
          "CostGCC",
          "UnaryEarlinessTardiness",
          "WeightedSubcircuits",
          "SequenceMdd",
          "VectorBinpacking",
          "CostNetworkBound",
          "TimeIndexedBound",
          "ColouredSpanningTree");

  @TestFactory
  Stream<DynamicTest> globalsWakeOnEveryChangeAndRestoreTheirState() {
    List<String> wanted = Arrays.stream(CASES.split(",")).filter(w -> !w.isBlank()).toList();
    return ConsistencyChecker.cases().stream()
        .filter(c -> wanted.isEmpty() || wanted.stream().anyMatch(w -> c.name().contains(w.trim())))
        .map(
            c ->
                DynamicTest.dynamicTest(
                    c.name(),
                    () -> {
                      Tally tally = check(c, INSTANCES, c.name().hashCode());
                      if (REPORT) {
                        System.out.println(tally);
                      }
                      assertThat(tally.errors).as(tally.toString()).isEmpty();
                      // a repeated variable may weaken a propagator; only soundness is checked
                      if (!ConsistencyChecker.REPEATED
                          && HISTORY_DEPENDENT.stream().noneMatch(c.name()::startsWith)) {
                        // a re-run that prunes more is a propagator that is not idempotent, which
                        // the store allows; a fresh store or a backtracked node that prunes
                        // differently is not
                        assertThat(new int[] {tally.missed, tally.stale, tally.replayDiffers})
                            .as(tally.toString())
                            .containsOnly(0);
                      }
                    }));
  }
}
