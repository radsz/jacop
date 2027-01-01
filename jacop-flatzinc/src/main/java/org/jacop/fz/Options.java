/*
 * Options.java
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

import java.io.FileInputStream;
import java.io.FileNotFoundException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.function.IntSupplier;
import java.util.function.LongSupplier;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.presolve.Derivation;
import org.jacop.presolve.Probing;
import org.jacop.presolve.Rule;
import org.jacop.search.free.FreeSearch;

/**
 * It parses the options provided to flatzinc parser/executable. It contains information about all
 * options used for a given flatzinc file.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class Options {

  public RestartType restartType = RestartType.NONE;
  FileInputStream file;
  String fileName;
  boolean all;
  boolean verbose;
  boolean statistics;
  boolean searchStatistics;
  boolean freeSearch;
  boolean freeSearchWithoutAnnotation = true;
  boolean newFreeSearchEngine = true;
  final Map<String, String> freeConfig = new HashMap<>();
  private long randomSeed;
  boolean restartGiven;
  int timeOut;

  /** The time the options were read; the time-out counts from it. */
  private long startTime = System.currentTimeMillis();

  int numberSolutions = -1;
  // -a given, and the last -n a limit (not 0): -a is then ignored, which is reported once
  private boolean allGiven;
  private boolean limitGiven;
  boolean interval;
  boolean precisionDefined;
  double precision;
  // --gap, as a fraction; negative when off
  double gap = -1;
  double format;
  boolean boundConsistency;
  boolean runSearch = true;
  boolean useSat;
  // the default can be changed by the system property jacop.lcg ("on" or "off"), for example to
  // run the FlatZinc test suites, whose expected outputs were recorded without LCG
  boolean lcg = !"off".equals(System.getProperty("jacop.lcg", "on"));
  // whether --lcg was given; without it, LCG is left out for models it does not support
  boolean lcgGiven;
  // why LCG asked for with --lcg is not used for this model, or null
  String lcgIgnored;
  boolean lp = true;
  // --proof: the path prefix of the VeriPB proof (.pbp) and its OPB model (.opb), or null
  String proof;

  // whether --proof was given, whether or not the proof is written
  private boolean proofGiven;
  LinearRelaxation.Simplex lpSimplex = LinearRelaxation.Simplex.DENSE;
  int threads = 1;
  // the portfolio thread this model is solved in, or null
  Portfolio.Worker portfolioWorker;
  // the default can be changed by the system property jacop.presolve, for example to run the
  // FlatZinc test suites with presolve
  Presolve presolve =
      Objects.requireNonNullElse(
          presolveMode(System.getProperty("jacop.presolve", "off")), Presolve.OFF);
  boolean presolveImplied;
  boolean symmetry = true;
  // whether --symmetry was given; without it, the system property jacop.symmetry ("on", or
  // "presolve" to break symmetries only with presolve, as the FlatZinc test suites do) decides
  boolean symmetryGiven;
  boolean presolveDual = true;
  // solve the independent components the objective does not depend on before search
  boolean components = !"off".equals(System.getProperty("jacop.components", "on"));
  int presolveRounds = Derivation.DEFAULT_ROUNDS;
  Rule.Timing presolveLevel =
      Objects.requireNonNullElse(
          presolveLevel(System.getProperty("jacop.presolve.level", "exhaustive")),
          Rule.Timing.EXHAUSTIVE);
  double presolveAbort = Derivation.DEFAULT_ABORT_FACTOR;
  long presolveTime = -1;
  double presolveRestart;
  boolean presolveTabling = Boolean.getBoolean("jacop.presolve.tabling");
  Probing.Mode probe =
      Objects.requireNonNullElse(
          probeMode(System.getProperty("jacop.presolve.probe", "sac")), Probing.Mode.SAC);
  long probeBudget = 1000;
  boolean complementarySearch;
  float decay = 0.99f;
  double step = 0.0d;
  boolean debug;
  String outputFilename = "";
  int restartLimit;
  int scale = 250;
  double base = 1.5;

  /**
   * It constructs an Options object and parses all the parameters/options provided to flatzinc to
   * jacop parser.
   *
   * @param args arguments to flatzinc to jacop parser.
   */
  public Options(String[] args) {
    joinNextSubRun();

    if (args.length == 0) {
      IO.println("fz2jacop: no model file specified");
      IO.println("fz2jacop: use --help for more information.");
      System.exit(1);
    } else if (args.length == 1) {
      parseSingleArg(args[0]);
    } else {
      parseMultipleArgs(args);
    }
  }

  private void parseSingleArg(String arg) {
    if ("-h".equals(arg) || "--help".equals(arg)) {
      printHelpAndExit();
    }
    fileName = arg;
  }

  private void printHelpAndExit() {
    IO.println(
        """
        Usage: java org.jacop.fz.Fz2jacop [<options>] <file>.fzn
        Options:
            -h, --help
                Print this message.
            -a, --all, --all-solutions
            -v, --verbose
                Print more: with -s also the statistics of JaCoP's own components (lcg*,
                presolve*, lp*, components*, lns*, ls*, symmetry*, probe*, portfolio*, ...)
                and each improvement of the objective's bound (objectiveBound).
            -t <value>, --time-out <value>
                <value> - time in milisecond.
            -s, --statistics
                Print the standard FlatZinc statistics (nodes, failures, restarts, peakDepth, ...).
            --search-statistics
                As -s, and also the statistics of JaCoP's own components, as -s -v but without
                the -v output after each solution. -debug together with -s does the same.
            -n <value>, --num-solutions <value>
                <value> - limit on solution number; 0 means no limit, as -a.
            --gap <percent>
                optimisation: stop once the best solution is within <percent> % of the
                objective's proved bound, |best - bound| <= percent/100 * |best|, as MIP solvers'
                relative gap. The best solution is printed without "==========", since it is not
                proved optimal. With -s -v (or --search-statistics), every improvement of the
                bound is printed at once as %%%mzn-stat: objectiveBound=<value>.
            -f free search; no need to follow search annotations.
            --free-engine <value> engine for free search; one of "new" (default), "legacy"
            --default-search <value> search for a model without search annotation; one of
                "free" (default; as with -f), "input" (input order, splitting the domains)
            --free-config <key=value,...> settings of the new free search engine, for experiments:
                heuristic=chs|domwdeg|cacd|pick|frba|rr|afc (chs default for satisfaction,
                domwdeg for optimisation; rr: round robin over runs of
                rr-set=cacd;pick;frba, rr-runs=<runs each> (1); pick-mode=3|0), lc=<k>, phase=0|1,
                restarts=geometric|luby|none,
                set-heuristic=input|afc (set variables: input order (default) or largest
                accumulated failure count and degree),
                scale=<failures>, base=<growth of geometric restarts> (100, 1.5; optimisation 10, 1.05),
                restart-on-solution=0|1, objective-last=0|1, interleave=restart|solution|none,
                nogoods=0|1 (nogoods from restarts, default 1),
                impact=<n> (bound-impact values for optimisation, on domains up to n values; 0 = off),
                impact-until=first|always, impact-every=<k> (probe in the first run and every k-th),
                value-impact=<n> (optimisation: values chosen by their bound on the objective,
                ties to the last solution, on domains up to n values; default 64, 0 = off),
                value-impact-time=<share> (most of the time spent on those probes, default 0.25),
                restart-reset=0|1 (restart limits start again after each solution; 1 for optimisation),
                flush=<k> (forget the dom/wdeg weights every k restarts; 0 = never; 32 for optimisation),
                lcg-branching=alternate|auto|literals|activity (with --lcg: alternate (default)
                takes turns at restarts with the annotation, or dom/wdeg without one, the SAT
                solver's decisions on literals with phase false, and activity branching on the
                most active variable; literals only those decisions; auto as literals, with
                activity branching from 1000 conflicts to a first solution; activity the activity
                branching, in runs alternated with the annotation),
                interleave=restart|solution|none (with --lcg: default restart; none with literals
                and auto),
                fixed-restarts=off|replay|alternate|turns (with --lcg, without -f, for a model
                with a search annotation: off (default) never restarts and follows the
                annotation, as the fixed search category of the MiniZinc Challenge requires;
                replay restarts and follows the annotation in every run; alternate takes turns
                between runs of the annotation and activity branching; turns between runs of
                the annotation, the SAT solver's decisions on literals and activity branching),
                fixed-restarts-from=start|solution (restarts from the start or only after a
                first solution),
                fixed-core=<share> (with --lcg, without -f, a linear objective and an
                annotation: when branch and bound under the annotation has no solution after
                fixed-core-delay of the time, default 0.15, the core-guided phase of -f runs for
                this share of the time; default 0 = off, as it does not follow the annotation),
                fixed-first=<share> (with --lcg, without -f, an objective and an annotation
                without restarts: the annotation's search without learning runs first for this
                share of the time, default 0.005, at most fixed-first-max ms, default 1000;
                0 = off; LCG then gets fixed-first-lcg times as long, default 3, at least
                fixed-first-lcg-min ms, default 1000, to find a better solution, or gives way to
                the search without learning if that search ran fixed-first-rate times as many
                nodes per second, default 3),
                fixed-completion=output|activity (with --lcg, without -f, for a model with a
                search annotation: output (default) decides the output variables the annotation
                leaves open in input order, lower half first, as fixed search without --lcg does;
                activity leaves them to activity branching, as before),
                lcg-lb=<share> (with --lcg: conflicts of objective lower-bound runs per
                conflict of branch and bound, default 0.5; 0 = off),
                lcg-shave=on|off (with --lcg: a lower-bound run tries obj <= lb + step - 1,
                the step doubling after each proof and halving after a run out of conflicts,
                instead of raising the bound by 1 per run; default on),
                lcg-lb-growth=<factor> (with --lcg: the lower-bound share grows by this factor
                after each round without a better solution, up to 4, and resets on one;
                default 1 = fixed share),
                lcg-slow-rate=<conflicts per second> (with --lcg and an objective: LCG
                that makes fewer conflicts per second by lcg-slow-at, has a solution and
                stopped making progress, gives way to free search without learning,
                default 300; 0 = off),
                lcg-slow-literal=<conflicts per second> (with lcg-slow-rate: the slow rate is
                at least this many conflicts per second per literal of an average learnt
                clause, default 5; 0 = off),
                lcg-slow-depth=<decisions> (with lcg-slow-rate: LCG with a solution that
                makes at least this many decisions per conflict and more conflicts than
                solutions is kept at any rate, default 100; 0 = off),
                lcg-slow-depth-rate=<conflicts per second> (lcg-slow-depth holds only below
                this many conflicts per second, default 50),
                lcg-slow-depth-length=<literals> (lcg-slow-depth holds only while the learnt
                clauses have at most this many literals on average, default 200),
                lcg-slow-at=<share> (share of the time limit at which lcg-slow-rate is
                checked, default 0.1),
                lcg-slow-unsolved=<conflicts per second> (with --lcg and an objective: LCG
                without a solution that makes fewer conflicts per second by lcg-slow-at gives
                way to free search without learning, and fixed search to the search
                annotation without learning, default 30; 0 = off),
                lcg-slow-unsolved-late=<share> (with --lcg, -f and an objective: LCG that
                makes fewer than lcg-slow-rate conflicts per second and has no solution
                after this share of the time limit gives way to free search without
                learning, default 0.5; 0 = off),
                free-first=<share> (with --lcg, -f and an objective that sums at least four
                squares: free search without learning runs first for this share of the
                time limit, then LCG goes on from its best solution, default 0.1; 0 = off),
                first-input=<runs> (-f, an objective and no search annotation: after slow
                LCG gave way without a solution, one free search run in this many fixes the
                variables in the model's order with their least values, until the first
                solution; default 2, 0 = off),
                lcg-slow-stall=<share> (a slow LCG goes on while, in the last window of
                this share of the time limit, it raised the bound or its best cost fell by
                lcg-slow-gain of itself; default 0.05), lcg-slow-gain=<share> (default 0.005),
                lcg-slow-bound-gain=<share> (a bound raise in the window counts when it
                closes this share of the gap to the best cost, default 0.0005),
                lcg-core=<share> (with --lcg and a linear objective: share of the time for
                core-guided search before branch and bound, default 0.5, 0.1 with
                objective cost variables; 0 = off),
                lcg-core-call=<conflicts> (core-guided search stops when one solver call needs
                more, default 5000),
                lcg-booleans-first=on|off|turns|until-solution (with --lcg: activity branching
                decides the 0/1 variables before the others (on), or all variables in one order
                of activity (off); turns changes between the two at each restart, and
                until-solution (default) does so only until the first solution, then is on,
                and only once lcg-booleans-first-after=<conflicts> passed without a solution,
                default 2000),
                lcg-lp-branching=auto|on|off (with --lcg and a linear relaxation: decisions
                from the relaxation's solution in the annotation's runs under -f, and at the start
                of the activity runs of fixed-restarts; auto, the default, uses them when the
                relaxation has value columns, or under -f tree cuts),
                rect-placement=first|always|off (with --lcg: the runs of the default
                branching place the rectangles of diffn constraints one at a time, bottom-left,
                before the other decisions until the first solution (first, default; not in
                satisfaction models), in all of them (always), or never),
                slot-dive=on|off (with --lcg, optimisation: before the search a dive without
                learning fills the variables of a cardinality with fixed counts that covers the
                search variables in model order, largest value first, and its solution starts
                the default branching; default on), slot-dive-share=<share> (its share of the
                time limit, default 0.05),
                lcg-keep=0|1 (with --lcg: 1 lets a run that improved the best solution keep its
                way of branching at the next restart; steadier between seeds, default 0),
                lcg-literal-runs=<n>, lcg-literal-runs-solved=<n> (with --lcg and an
                annotation: runs on literals in each turn of the annotation, the literals and
                activity branching, before and after a first solution; defaults 1 and 6),
                lcg-annotation-drop=<n> (with --lcg and an annotation: after n conflicts without a
                solution the turns of the annotation are dropped and the literals and activity
                branching take turns; default 50000, 0 never),
                lcg-chain-limit=<n> (with --lcg: linked bound literals per variable past which
                short reasons on its new bounds are used once, not kept, so its chain
                [x >= v] -> [x >= u] stops growing; default 64, a huge value turns it off),
                lcg-assume-level=0|1 (with --lcg: 1 puts the assumptions of core-guided,
                neighbourhood and lower-bound runs on one decision level, kept at restarts;
                0 gives each its own level, default 1),
                lcg-chrono=<n> (with --lcg: runs that follow the search annotation, or the
                default branching of free search, backtrack one level after a conflict
                instead of a backjump over more than n levels; default 10, 0 always, -1 never),
                lcg-bisect=<gap> (with --lcg and an objective: dichotomic probes of the
                objective's bound, obj <= the middle of [lower bound, best - 1], until the
                relative gap is at most this share of the best solution, then branch and bound;
                replaces the core-guided phase; default 0 = off),
                portfolio-bisect=<gap> (with -p 2 or more and an objective: the second thread
                runs lcg-bisect=<gap> and proves lower bounds for the others, in place of the
                last thread of the default layout; e.g. 0.1; default 0 = off),
                lcg-shared-phase=0|1 (with --lcg, -p 2 or more and an objective: 1 lets activity
                branching prefer the values of a better solution of another thread when it takes
                up its bound; default 1),
                portfolio-one-parse=0|1 (with -p 2 or more: 1 reads the model once and every
                thread builds its store from that reading; 0 lets each thread read it; default 1),
                share-clauses=<size>, share-lbd=<lbd> (with --lcg and -p: the LCG threads share
                learnt clauses of at most this size and LBD, default 8 and 2, and root bounds,
                at restarts; share-clauses=0 = off),
                lcg-split=<n> (with --lcg: a linear constraint of more than n terms becomes sums of
                blocks of about sqrt of its size, for shorter explanations; default 20; 0 = off),
                lcg-split-tree=0|1 (with lcg-split: blocks of at most n terms, and a sum of blocks
                of more than n terms split again, so a sum of more than n*n terms becomes a tree of
                sums; default 1),
                probe=<share> (optimisation: failures of objective probes, runs with the objective
                at its lower bound or a growing offset above it, per failure of the other runs;
                default 0.05, 0 = off), probe-fails=<n> (fail limit of the first probe, default 100),
                lns=0|1 (adaptive large neighbourhood search for optimisation, default 1),
                lns-share=<share> (propagations of neighbourhood runs per propagation of the other
                runs, default 0.8; with --lcg time per unit of time, default 3), lns-fails=<failures> (one neighbourhood run, default 100),
                lns-conflicts=<conflicts> (with --lcg: one neighbourhood run, default 200),
                lns-stall=<factor> (with --lcg: neighbourhood runs pause while no better solution has
                come for factor times the time to the last one, default 2, 0 = never),
                lns-stall-min=<ms> (with --lcg: the shortest such pause, default 30000),
                lns-routes=0|1 (route removal and related-customer neighbourhoods over the vehicle
                routes of two-index vrp models, default 1),
                lns-successors=0|1 (the same neighbourhoods over all_different successor lists with
                self-loops that index the variables of the nodes, default 1),
                lns-defined=0|1 (leave variables defined by a constraint out of the neighbourhoods,
                default 1), lns-kinds=<kind>+<kind>... (the neighbourhoods used, of random, graph,
                propagation, objective, constraints, scheduling, packing, routes, related, blocks, rins;
                default all), lns-blocks=0|1 (whole blocks of the decomposition bound as
                neighbourhoods, default 1), lns-rins=0|1 (relax the variables farthest from the
                linear relaxation, default 1),
                lcg-core-delay=<share> (share of the time for branch and bound between a short
                core-guided probe and the rest of core-guided search, default 0.05; 0 = core-guided
                search first), lcg-core-probe=<share> (share of the time for that probe, default 0.02);
                these shares are of the solver's work, counted against -t (or lcg-core-time=<ms>
                without -t, default 60000) at a fixed rate, not of the clock, so runs repeat
                pump=1|0 (with -f, also with --lcg: the feasibility pump over the linear
                relaxation with the value encodings and table hulls, at the root, for values the
                first run follows; default 0 = off), pump-max=<ms> (its time, default a tenth of
                the time left, at most 30000), pump-iterations=<n> (its rounds, default 200),
                ls=<share> (with -f, also with --lcg: local search before the search, for this share
                of the time left; default 0 = off), ls-max=<ms> (caps that time),
                ls-patience=<ms> (local search stops after this long without a solution or fewer
                violated constraints, default 1000; 5000 for ls-auto), ls-auto=1|0 (1, the default:
                without ls, a disjunctive scheduling model whose cost is the makespan gets the
                critical-path tabu search alone for half of the time left, until it stalls),
                ls-lex=1|0 (1, the default: without ls, a model whose own lex-leader constraints
                are a symmetry of it gets local search for half of the time left, until it stalls,
                with those constraints left to its canonicalizer), ls-moves=fj|walk (fj, the default:
                feasibility jump, the best jump of a sample of variables, all violated constraints
                weigh more at a minimum; walk: a step moves a variable of one violated constraint),
                ls-perm=1|0 (1, the default: an all different constraint over one domain of as many
                values as variables is kept by moving its variables only by swaps),
                ls-sched=<kind>+<kind>... (the critical-path neighbourhoods of the tabu search over
                the machine sequences of a disjunctive scheduling model whose cost is the makespan,
                of ns: swap the first two and last two operations of each critical block, n1: swap
                any two adjacent ones, n4: move one to the front or back of its block; default
                ns+n4; 0 = off)
                ls-implied=1|0 (1, the default: the redundant constraints JaCoP adds are not
                evaluated), ls-sym=1|0 (1, the default: the symmetry breaking constraints JaCoP
                adds are not evaluated; a solution is moved onto a symmetric one that holds them),
                ls-keys=1|0 (1, the default: the other columns of a table with a key column follow
                the key as definitions), ls-follow=1|0 (1, the default: a variable of the lists of
                element constraints list[index] = y that nothing else reads is not moved but takes
                the value of y most of the element constraints selecting it ask for)
            -r <value> --random-seed <value> use value as the random seed for random number generators the solver is using (default 0).
            -b, --bound - use bounds consistency whenever possible;
                overrides annotation ":: domain" and selects constraints
                implementing bounds consistency (default false).
            -sat use SAT solver for boolean constraints.
            --lcg [on|off] solve integer and Boolean models with lazy clause generation (JaSAT
                as the SAT core); the search annotation takes turns at restarts with the SAT
                core's decisions and activity branching (see fixed-restarts), or with -f
                the SAT core's decisions on literals take turns with activity branching and
                the annotation (see lcg-branching of --free-config). On by default ("--lcg off"
                turns it off); left out by default for models with float variables, for
                satisfaction problems asking for more than one solution (-a, -n), and with -sat.
            --proof <prefix> with --lcg (turned on), write a VeriPB 3 proof of the search to
                <prefix>.pbp and the OPB model it is checked against to <prefix>.opb
                (veripb <prefix>.opb <prefix>.pbp); one thread, the core-guided phase (without
                its at-most-one groups) and branch and bound, without lower-bound and
                neighbourhood runs, bounds consistency (as -b), the linear relaxation over
                the linear constraints only (no cuts, no rows of other constraints), each
                deduction of it a pol step; a search stopped by the time limit concludes the
                lower bound it proved. The model is the store
                at the start of the search, over linear, clause and reified linear constraints.
            --lp <value> the linear relaxation of the linear constraints as a propagator, solved
                by a dual simplex during search; its deductions are integer combinations of the
                rows, explained under --lcg; one of "on" (default, the dense simplex), "off",
                "sparse" (the sparse simplex, for large sparse relaxations), "lazy" (the sparse
                simplex with rows added and removed lazily).
            -p <value>, --parallel <value> solve with a portfolio of <value> threads: the
                options given, then free search and lazy clause generation with other
                settings; they share the objective value of the best solution. One thread
                (default 1) for all solutions of satisfaction problems (-a, -n) and for
                models with float variables.
            --presolve <value> presolve the model before search; one of "off" (default), "on",
                "check" (as "on", and every solution is checked against the loaded model)
            --presolve-implied <value> with presolve, post the constraints implied by
                all-different constraints (sum bounds); "off" (default) or "on"
            --symmetry <value> break the symmetries of the model: variable
                symmetries with lex-leader constraints (a lex chain for interchangeable columns),
                interchangeable values with value precedence; one of "on" (default), "off". Off
                when a satisfaction problem asks for more than one solution (-a, -n).
            --presolve-dual <value> dual reductions in presolve, "on" (default) or "off"; they
                run only when one solution or an optimum is searched for
            --components <value> before search, find one solution of each independent part of
                the model that the objective does not depend on, and fix it (for satisfaction,
                of each part but the largest); "on" (default) or "off". Off when a satisfaction
                problem asks for more than one solution (-a, -n).
            --presolve-rounds <value> the most rounds of presolve rules, each followed by
                propagation, before presolve stops short of a fixpoint (default 10).
            --presolve-level <value> the costliest presolve rules to run: "fast" (linear
                rules only), "medium" (also at-most-ones, duplicate and dominated constraints,
                cumulative reductions) or "exhaustive" (default; also probing, tabling and implied
                constraints). A costlier class runs only after a round of
                the cheaper ones found little.
            --presolve-abort <value> the share of the variables a round of presolve rules must
                change to go back to the fast rules (default 0.001); below it the rounds move to
                the next class, and after the costliest class they stop
            --presolve-restart <value> under --lcg, presolve the root again at a restart once
                the root facts learnt since the last time number this share of the integer
                variables (SCIP's restartfac is 0.025): constraints the root satisfies are left
                out. Default 0 (off); independent of --presolve
            --presolve-time <ms> time the rounds of presolve rules may take (default a
                twentieth of the time limit, unlimited without one)
            --presolve-tabling replace small groups of constraints by the tables of their
                solutions when presolving (default false)
            --presolve-probe <value> with --presolve, probe the root in the presolve rounds; one
                of "off", "shave" (bound shaving and failed-literal probing of 0-1
                variables), "sac" (default; as "shave", and every value of small
                domains)
            --presolve-probe-budget <ms> time probing may take (default 1000)
            -cs, --complementary-search - gathers all model, non-defined
                 variables to create the final search (with -a the output
                 variables first, so each output solution is printed once)
            -i, --interval print intervals instead of values for floating variables
            --precision <value> defines precision for floating operations
                overrides precision definition in search annotation.
            --format <value> defines print-out format (uses precision method)
                for floating-point variables.
            -o, --outputfile defines file for solver output
            -d, --decay decay factor for accumulated failure count (afc)
                 and activity-based variable selection heuristic
            --step <value> distance step for cost function for floating-point optimization
            --restart <value> defines restart search; one of "none", "constant", "linear", "luby", "geometric"
            --restart-base <value> base for geomteric restart search
            --restart-scale <value> scale for restart search
            --restart-limit <value> limits number of restarts in restart search
        """);
    System.exit(0);
  }

  private void parseMultipleArgs(String[] given) {
    String[] args = splitValues(given);
    int i = 0;
    while (i < args.length - 1) {
      try {
        i = parseOption(args, i);
      } catch (NumberFormatException _) {
        // the value of a numeric option, or the file name after an option without its value
        throw new IllegalArgumentException(
            "option " + args[i] + ": " + args[i + 1] + " is not a valid number");
      }
    }
    fileName = args[args.length - 1];
    if (allGiven && limitGiven) {
      optionMessage(
          "%% Option -a ignored since number of solutions has been specified by option -n");
    }
    checkProof();
  }

  // --proof without LCG: the run goes on as without --proof
  private void checkProof() {
    if (proof != null && !lcg) {
      proof = null;
      if (!Portfolio.inThread()) {
        IO.println("%% --proof ignored: it needs --lcg");
      }
    }
  }

  /**
   * Splits each --name=value before the file name into --name and value, as the options are read.
   *
   * @param args the command line, the file name last
   * @return the command line with every --name=value split
   */
  public static String[] splitValues(String[] args) {
    List<String> split = new ArrayList<>();
    for (int i = 0; i < args.length - 1; i++) {
      int eq = args[i].indexOf('=');
      if (args[i].startsWith("--") && eq > 2) {
        split.add(args[i].substring(0, eq));
        split.add(args[i].substring(eq + 1));
      } else {
        split.add(args[i]);
      }
    }
    split.add(args[args.length - 1]);
    return split.toArray(new String[0]);
  }

  // the value of the string option at i: the last argument is the model file, never a value, so
  // that
  // an option without its value (-o model.fzn) does not take the model file and write over it
  private static String value(String[] args, int i) {
    if (i + 1 >= args.length - 1) {
      throw new IllegalArgumentException(
          "option " + args[i] + ": no value before the file name " + args[args.length - 1]);
    }
    return args[i + 1];
  }

  private int parseOption(String[] args, int i) {
    String opt = args[i];
    switch (opt) {
      case "-a", "--all-solutions", "--all" -> i = handleAllSolutions(i);
      case "-t", "--time-out" -> i = handleTimeOut(args, i);
      case "-s", "--statistics" -> i = handleStatistics(i);
      case "--search-statistics", "-searchStatistics" -> i = handleSearchStatistics(i);
      case "-f", "--free-search" -> i = handleFreeSearch(i);
      case "--free-engine" -> i = handleFreeEngine(args, i);
      case "--free-config" -> i = handleFreeConfig(args, i);
      case "--default-search" -> i = handleDefaultSearch(args, i);
      case "-sat" -> i = handleSat(i);
      case "--lcg" -> i = handleLcg(args, i);
      case "--lp" -> i = handleLp(args, i);
      case "--proof" -> i = handleProof(args, i);
      case "-p", "--parallel" -> i = handleParallel(args, i);
      case "--presolve" -> i = handlePresolve(args, i);
      case "--presolve-implied" -> i = handlePresolveImplied(args, i);
      case "--symmetry" -> i = handleSymmetry(args, i);
      case "--presolve-dual" -> i = handlePresolveDual(args, i);
      case "--components" -> i = handleComponents(args, i);
      case "--presolve-rounds" -> i = handlePresolveRounds(args, i);
      case "--presolve-level" -> i = handlePresolveLevel(args, i);
      case "--presolve-abort" -> i = handlePresolveAbort(args, i);
      case "--presolve-time" -> i = handlePresolveTime(args, i);
      case "--presolve-restart" -> i = handlePresolveRestart(args, i);
      case "--presolve-tabling" -> i = handlePresolveTabling(i);
      case "--presolve-probe" -> i = handleProbe(args, i);
      case "--presolve-probe-budget" -> i = handleProbeBudget(args, i);
      case "-n", "--num-solutions" -> i = handleNumSolutions(args, i);
      case "--gap" -> i = handleGap(args, i);
      case "-v", "--verbose" -> i = handleVerbose(i);
      case "-i", "--interval" -> i = handleInterval(i);
      case "--precision" -> i = handlePrecision(args, i);
      case "--format" -> i = handleFormat(args, i);
      case "-b", "--bound" -> i = handleBound(i);
      case "-cs", "--complementary-search" -> i = handleComplementarySearch(i);
      case "-debug" -> i = handleDebug(i);
      case "-o", "--outputfile" -> i = handleOutputFile(args, i);
      case "-d", "--decay" -> i = handleDecay(args, i);
      case "--step" -> i = handleStep(args, i);
      case "-r", "--random-seed" -> i = handleRandomSeed(args, i);
      case "--restart" -> i = handleRestart(args, i);
      case "--restart-base" -> i = handleRestartBase(args, i);
      case "--restart-scale" -> i = handleRestartScale(args, i);
      case "--restart-limit" -> i = handleRestartLimit(args, i);
      default -> {
        IO.println("%% fz2jacop: not recognized option " + opt + "; ignored");
        i++;
      }
    }
    return i;
  }

  // a message about an option given: the threads of a portfolio read the options again, which the
  // run has read and reported on before they start
  private static void optionMessage(String message) {
    if (!Portfolio.inThread()) {
      System.err.println(message);
    }
  }

  private int handleAllSolutions(int i) {
    all = true;
    allGiven = true;
    if (numberSolutions == -1) {
      numberSolutions = Integer.MAX_VALUE;
    }
    return i + 1;
  }

  private int handleTimeOut(String[] args, int i) {
    timeOut = Integer.parseInt(args[++i]);
    return i + 1;
  }

  private int handleStatistics(int i) {
    statistics = true;
    return i + 1;
  }

  private int handleSearchStatistics(int i) {
    statistics = true;
    searchStatistics = true;
    return i + 1;
  }

  private int handleFreeSearch(int i) {
    freeSearch = true;
    return i + 1;
  }

  private int handleFreeEngine(String[] args, int i) {
    String engine = value(args, i++);
    switch (engine) {
      case "legacy" -> newFreeSearchEngine = false;
      case "new" -> newFreeSearchEngine = true;
      default -> optionMessage("%% Free search engine " + engine + " not known; ignored");
    }
    return i + 1;
  }

  private int handleDefaultSearch(String[] args, int i) {
    String search = value(args, i++);
    switch (search) {
      case "free" -> freeSearchWithoutAnnotation = true;
      case "input" -> freeSearchWithoutAnnotation = false;
      default -> optionMessage("%% Default search " + search + " not known; ignored");
    }
    return i + 1;
  }

  private int handleFreeConfig(String[] args, int i) {
    for (String setting : value(args, i++).split(",")) {
      String[] kv = setting.split("=", 2);
      if (kv.length == 2) {
        freeConfig.put(kv[0].strip(), kv[1].strip());
      } else {
        optionMessage("%% Free search setting " + setting + " not understood; ignored");
      }
    }
    return i + 1;
  }

  /** Writes no proof for this run, which goes on as without --proof; the caller has said why. */
  void dropProof() {
    proof = null;
  }

  private int handleProof(String[] args, int i) {
    proof = value(args, i++);
    proofGiven = true;
    lcg = true;
    lcgGiven = true;
    return i + 1;
  }

  private int handleSat(int i) {
    useSat = true;
    // -sat solves with CP and a SAT solver for the Boolean constraints, not with LCG
    if (!lcgGiven) {
      lcg = false;
    }
    return i + 1;
  }

  // --lcg alone turns LCG on; --lcg on|off sets it
  private int handleLcg(String[] args, int i) {
    lcgGiven = true;
    if (i + 1 < args.length - 1 && ("on".equals(args[i + 1]) || "off".equals(args[i + 1]))) {
      lcg = "on".equals(args[++i]);
    } else {
      lcg = true;
    }
    return i + 1;
  }

  private int handleLp(String[] args, int i) {
    switch (value(args, i++)) {
      case "on" -> {
        lp = true;
        lpSimplex = LinearRelaxation.Simplex.DENSE;
      }
      case "off" -> lp = false;
      case "sparse" -> {
        lp = true;
        lpSimplex = LinearRelaxation.Simplex.SPARSE;
      }
      case "lazy" -> {
        lp = true;
        lpSimplex = LinearRelaxation.Simplex.LAZY;
      }
      default -> optionMessage("%% Linear relaxation mode " + args[i] + " not known; ignored");
    }
    return i + 1;
  }

  private int handleParallel(String[] args, int i) {
    threads = Math.max(1, Integer.parseInt(args[++i]));
    return i + 1;
  }

  private int handlePresolve(String[] args, int i) {
    Presolve mode = presolveMode(value(args, i++));
    if (mode != null) {
      presolve = mode;
    }
    return i + 1;
  }

  private int handlePresolveImplied(String[] args, int i) {
    switch (value(args, i++)) {
      case "on" -> presolveImplied = true;
      case "off" -> presolveImplied = false;
      default -> optionMessage("%% Presolve-implied mode " + args[i] + " not known; ignored");
    }
    return i + 1;
  }

  private int handleSymmetry(String[] args, int i) {
    String mode = value(args, i++);
    switch (mode) {
      case "on" -> {
        symmetry = true;
        symmetryGiven = true;
      }
      case "off" -> {
        symmetry = false;
        symmetryGiven = true;
      }
      default -> optionMessage("%% Symmetry mode " + mode + " not known; ignored");
    }
    return i + 1;
  }

  private int handlePresolveDual(String[] args, int i) {
    switch (value(args, i++)) {
      case "on" -> presolveDual = true;
      case "off" -> presolveDual = false;
      default -> optionMessage("%% Presolve dual mode " + args[i] + " not known; ignored");
    }
    return i + 1;
  }

  private int handleComponents(String[] args, int i) {
    switch (value(args, i++)) {
      case "on" -> components = true;
      case "off" -> components = false;
      default -> optionMessage("%% Components mode " + args[i] + " not known; ignored");
    }
    return i + 1;
  }

  private int handlePresolveRounds(String[] args, int i) {
    int rounds = Integer.parseInt(args[++i]);
    if (rounds >= 1) {
      presolveRounds = rounds;
    } else {
      optionMessage("%% Presolve rounds must be at least 1; " + rounds + " ignored");
    }
    return i + 1;
  }

  private int handlePresolveLevel(String[] args, int i) {
    Rule.Timing level = presolveLevel(value(args, i++));
    if (level != null) {
      presolveLevel = level;
    }
    return i + 1;
  }

  private static Rule.Timing presolveLevel(String level) {
    return switch (level) {
      case "fast" -> Rule.Timing.FAST;
      case "medium" -> Rule.Timing.MEDIUM;
      case "exhaustive" -> Rule.Timing.EXHAUSTIVE;
      default -> {
        optionMessage("%% Presolve level " + level + " not known; ignored");
        yield null;
      }
    };
  }

  private int handlePresolveAbort(String[] args, int i) {
    double f = Double.parseDouble(args[++i]);
    if (f >= 0) {
      presolveAbort = f;
    } else {
      optionMessage("%% Presolve abort factor must be at least 0; " + f + " ignored");
    }
    return i + 1;
  }

  private int handlePresolveTime(String[] args, int i) {
    long t = Long.parseLong(args[++i]);
    if (t >= 0) {
      presolveTime = t;
    } else {
      optionMessage("%% Presolve time must be at least 0; " + t + " ignored");
    }
    return i + 1;
  }

  private int handlePresolveRestart(String[] args, int i) {
    double f = Double.parseDouble(args[++i]);
    if (f >= 0) {
      presolveRestart = f;
    } else {
      optionMessage("%% Presolve restart factor must be at least 0; " + f + " ignored");
    }
    return i + 1;
  }

  private int handlePresolveTabling(int i) {
    presolveTabling = true;
    return i + 1;
  }

  private int handleProbe(String[] args, int i) {
    Probing.Mode mode = probeMode(value(args, i++));
    if (mode != null) {
      probe = mode;
    }
    return i + 1;
  }

  private static Probing.Mode probeMode(String mode) {
    return switch (mode) {
      case "off" -> Probing.Mode.OFF;
      case "shave" -> Probing.Mode.SHAVE;
      case "sac" -> Probing.Mode.SAC;
      default -> {
        optionMessage("%% Probing mode " + mode + " not known; ignored");
        yield null;
      }
    };
  }

  private int handleProbeBudget(String[] args, int i) {
    probeBudget = Long.parseLong(args[++i]);
    return i + 1;
  }

  private static Presolve presolveMode(String mode) {
    return switch (mode) {
      case "off" -> Presolve.OFF;
      case "on" -> Presolve.ON;
      case "check" -> Presolve.CHECK;
      default -> {
        optionMessage("%% Presolve mode " + mode + " not known; ignored");
        yield null;
      }
    };
  }

  private int handleNumSolutions(String[] args, int i) {
    int n = Integer.parseInt(args[++i]);
    if (n < 0) {
      throw new IllegalArgumentException(
          "option " + args[i - 1] + ": " + n + " must be 0 (no limit) or more");
    }
    // 0: no limit, as -a (the convention of other FlatZinc solvers)
    numberSolutions = n == 0 ? Integer.MAX_VALUE : n;
    limitGiven = n > 0;
    if (numberSolutions > 1) {
      all = true;
    }
    return i + 1;
  }

  private int handleVerbose(int i) {
    verbose = true;
    return i + 1;
  }

  private int handleInterval(int i) {
    interval = true;
    return i + 1;
  }

  private int handlePrecision(String[] args, int i) {
    precisionDefined = true;
    precision = Double.parseDouble(args[++i]);
    if (precision >= 0) {
      FloatDomain.setPrecision(precision);
    } else {
      precision = FloatDomain.precision();
      optionMessage("%% Precisison parameter not correct; using default precision " + precision);
    }
    return i + 1;
  }

  private int handleGap(String[] args, int i) {
    if (i + 1 >= args.length) {
      throw new IllegalArgumentException("--gap needs a percentage");
    }
    double percent;
    try {
      percent = Double.parseDouble(args[++i]);
    } catch (NumberFormatException _) {
      throw new IllegalArgumentException("--gap " + args[i] + ": not a number");
    }
    if (percent < 0 || Double.isNaN(percent) || Double.isInfinite(percent)) {
      throw new IllegalArgumentException(
          "--gap " + args[i] + ": must be a percentage of 0 or more");
    }
    gap = percent / 100;
    return i + 1;
  }

  private int handleFormat(String[] args, int i) {
    format = Double.parseDouble(args[++i]);
    // 0 asks for infinitely many digits, which String.format cannot print
    if (format > 0) {
      FloatDomain.setFormat(format);
    } else {
      format = Double.MAX_VALUE;
      optionMessage("%% Format parameter not correct;");
    }
    return i + 1;
  }

  private int handleBound(int i) {
    boundConsistency = true;
    return i + 1;
  }

  private int handleComplementarySearch(int i) {
    complementarySearch = true;
    return i + 1;
  }

  private int handleDebug(int i) {
    debug = true;
    return i + 1;
  }

  private int handleOutputFile(String[] args, int i) {
    outputFilename = value(args, i++);
    return i + 1;
  }

  private int handleDecay(String[] args, int i) {
    decay = Float.parseFloat(args[++i]);
    if (decay < 0.0f || decay > 1.0f) {
      optionMessage("%% Decay parameter incorrect; assumed default value 0.99");
    }
    return i + 1;
  }

  private int handleStep(String[] args, int i) {
    step = Double.parseDouble(args[++i]);
    if (step < 0.0f) {
      optionMessage("%% Step for floating-point optimization is incorrect; assumed default step");
      step = 0.0d;
    }
    FloatDomain.setStep(step);
    return i + 1;
  }

  private int handleRandomSeed(String[] args, int i) {
    long seed = Long.parseLong(args[++i]);
    Store.setSeed(seed);
    randomSeed = seed;
    return i + 1;
  }

  /**
   * Returns the seed given with -r, or 0 when none was given.
   *
   * @return the seed
   */
  public long getRandomSeed() {
    return randomSeed;
  }

  private int handleRestart(String[] args, int i) {
    restartType = parseRestartType(args[++i]);
    restartGiven = true;
    return i + 1;
  }

  private RestartType parseRestartType(String type) {
    return switch (type) {
      case "none" -> RestartType.NONE;
      case "constant" -> RestartType.CONSTANT;
      case "linear" -> RestartType.LINEAR;
      case "luby" -> RestartType.LUBY;
      case "geometric" -> RestartType.GEOMETRIC;
      default ->
          throw new IllegalArgumentException("Wrong argument " + type + " for option \"-restart\"");
    };
  }

  private int handleRestartBase(String[] args, int i) {
    base = Double.parseDouble(args[++i]);
    return i + 1;
  }

  private int handleRestartScale(String[] args, int i) {
    scale = Integer.parseInt(args[++i]);
    return i + 1;
  }

  private int handleRestartLimit(String[] args, int i) {
    restartLimit = Integer.parseInt(args[++i]);
    return i + 1;
  }

  /**
   * It returns the file input stream for the file containing flatzinc description.
   *
   * @return file containing flatzinc description.
   */
  public FileInputStream getFile() {
    if (openFile() == null) {
      System.exit(1);
    }

    return file;
  }

  /**
   * Opens the file containing the flatzinc description, or reports that it is not found.
   *
   * @return the file, or null when it is not found
   */
  FileInputStream openFile() {
    try {
      file = new FileInputStream(fileName);
    } catch (FileNotFoundException _) {
      IO.println("% Flatzinc2JaCoP Parser Version 1.0:  File " + fileName + " not found.");
      return null;
    }

    return file;
  }

  /**
   * It returns the file name for the file containing flatzinc description.
   *
   * @return file name containing flatzinc description.
   */
  public String getFileName() {
    return fileName;
  }

  /**
   * It returns true if the search for all solution has been requested.
   *
   * @return true if the search for all solution should take place, false otherwise.
   */
  public boolean getAll() {
    return all;
  }

  /**
   * It returns true if the verbose mode has been requested.
   *
   * @return true if the verbose mode is active, false otherwise.
   */
  public boolean getVerbose() {
    return verbose;
  }

  /**
   * The relative optimality gap at which optimisation stops (--gap), as a fraction.
   *
   * @return the gap, or a negative number when there is none
   */
  public double gap() {
    return gap;
  }

  /**
   * It returns true if the search statistics are to be displayed.
   *
   * @return true if the search statistics are to be displayed, false otherwise.
   */
  public boolean getStatistics() {
    return statistics;
  }

  /**
   * It returns true if the statistics of JaCoP's own components (LCG, presolve, LP, LNS, local
   * search, symmetry, probing, components, portfolio) are printed as well as the standard FlatZinc
   * ones: with -s and -v, with --search-statistics (the same as -s -v, kept for scripts), or with
   * -s and -debug.
   *
   * @return true if the extra statistics are printed, false otherwise.
   */
  public boolean searchStatistics() {
    return statistics && (verbose || searchStatistics || debug);
  }

  /**
   * It returns time out set for the search.
   *
   * @return the value of the timeOut (in seconds), 0 if no time-out was set.
   */
  public int getTimeOut() {
    return timeOut;
  }

  /**
   * It returns the part of the time-out that is left. The time-out covers the whole run, building
   * the model included, so it counts from the time the options were read.
   *
   * @return the time left in milliseconds, at least 1; 0 if no time-out was set.
   */
  public int getRemainingTimeOut() {
    if (timeOut <= 0) {
      return 0;
    }
    if (searchStore != null) {
      return (int) Math.max(1, timeOut - virtualSearchMillis());
    }
    return (int) Math.max(1, timeOut - (System.currentTimeMillis() - startTime));
  }

  // under the virtual clock, once the search started: its store, and the calls of consistency of
  // the store at its start
  private Store searchStore;
  private long searchStartCalls;

  /**
   * Under the virtual clock ({@link CdclSolver#VIRTUAL_CLOCK}), starts the clock of the search:
   * from now on the time left ({@link #getRemainingTimeOut()}, {@link #timeLeft()}) is the time-out
   * less the calls of consistency of the store since now, {@link
   * FreeSearch#VIRTUAL_PROPAGATIONS_PER_MS} to a millisecond, as the depth-first search counts its
   * time-out. On the wall clock, the time left when a search was set up gave it a time-out that
   * depended on how long reading the model took, and a search stopped by a node budget went on or
   * not by the wall clock. Without the virtual clock, or once the clock runs, nothing changes.
   *
   * @param store the store of the search
   */
  void startVirtualSearchClock(Store store) {
    if (CdclSolver.VIRTUAL_CLOCK && searchStore == null) {
      searchStore = store;
      searchStartCalls = store.numberConsistencyCalls;
    }
  }

  /**
   * A run solved as one of several in turn (a subproblem of {@link Goals}) under the virtual clock:
   * the options of the run and of its portfolio workers, so that the caller can read the virtual
   * time the run spent ({@link #spentMillis}), and the end of the wall-clock guard of the whole
   * calling run, which the set-up of the run keeps instead of one of its own.
   */
  static final class SubRun {

    private final List<Options> runs = new ArrayList<>();
    private final long wallEnd;

    /**
     * Creates the shared part of a run solved in turn.
     *
     * @param wallEnd the end of the wall-clock guard of the calling run, as given by {@link
     *     System#currentTimeMillis()}
     */
    SubRun(long wallEnd) {
      this.wallEnd = wallEnd;
    }

    private synchronized void add(Options o) {
      runs.add(o);
    }

    /**
     * The options of the run and of the workers of its portfolio, in the order they were made.
     *
     * @return a copy of the list
     */
    synchronized List<Options> runs() {
      return new ArrayList<>(runs);
    }

    /**
     * The virtual milliseconds the run spent: the most that one of its searches (the run, or a
     * worker of its portfolio) spent on all its clocks ({@link #virtualMillisSpent}).
     *
     * @return the milliseconds
     */
    synchronized long spentMillis() {
      long most = 0;
      for (Options o : runs) {
        most = Math.max(most, o.virtualMillisSpent());
      }
      return most;
    }
  }

  // the run that the options created next in this thread belong to ({@link #solveAsSubRun})
  private static final ThreadLocal<SubRun> NEXT_SUB_RUN = new ThreadLocal<>();

  // the run solved in turn that these options belong to, or null
  private SubRun subRun;

  // the virtual milliseconds the run spent on all its clocks, once its search was set up
  private LongSupplier virtualSpent;

  /**
   * Solves a model as a run in turn: the options created in this thread while the call runs (those
   * of the front end, {@link Fz2jacop#callMain}, which keeps the thread) belong to the run, and a
   * portfolio passes it on to the options of its workers ({@link #joinSubRun}).
   *
   * @param run the run
   * @param call the call that solves the model
   * @return the exit status of the call
   */
  static int solveAsSubRun(SubRun run, IntSupplier call) {
    NEXT_SUB_RUN.set(run);
    try {
      return call.getAsInt();
    } finally {
      NEXT_SUB_RUN.remove();
    }
  }

  // joins the run solved in turn that this thread solves, if any
  private void joinNextSubRun() {
    SubRun run = NEXT_SUB_RUN.get();
    if (run != null) {
      subRun = run;
      run.add(this);
    }
  }

  /**
   * Makes these options, those of a worker of a portfolio, part of the run in turn of the options
   * of the portfolio, if any: the worker's thread is not the one that started the run.
   *
   * @param portfolio the options of the portfolio
   */
  void joinSubRun(Options portfolio) {
    if (portfolio.subRun != null) {
      subRun = portfolio.subRun;
      subRun.add(this);
    }
  }

  /**
   * Sets how the run reads the virtual milliseconds it spent on all its clocks (the calls of
   * consistency of its search and the work of its SAT solvers), from the start of its search.
   *
   * @param spent the clock
   */
  void measureVirtualTimeWith(LongSupplier spent) {
    virtualSpent = spent;
  }

  /**
   * The virtual milliseconds the run spent on all its clocks ({@link #measureVirtualTimeWith}), or
   * on the clock of its search alone; 0 before its search.
   *
   * @return the milliseconds
   */
  long virtualMillisSpent() {
    return virtualSpent != null ? virtualSpent.getAsLong() : virtualSearchMillisSpent();
  }

  /**
   * The milliseconds of the virtual clock of the search since it started, 0 when it has not started
   * (no virtual clock, or no search).
   *
   * @return the milliseconds
   */
  long virtualSearchMillisSpent() {
    return searchStore == null ? 0 : virtualSearchMillis();
  }

  // the milliseconds of the virtual clock of the search since it started
  private long virtualSearchMillis() {
    return (searchStore.numberConsistencyCalls - searchStartCalls)
        / FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
  }

  /**
   * Moves the start of the run back, as if reading the model had taken that long (for tests).
   *
   * @param millis the milliseconds the run started earlier
   */
  void startedEarlier(long millis) {
    startTime -= millis;
  }

  /**
   * Tells whether a search stopped by a limit of its own (a node budget) before the time-out may go
   * on: no time-out is set, or more than a millisecond of it is left. A run without a time-out has
   * no remaining time ({@link #getRemainingTimeOut()} is 0), so a node budget must not be read as
   * the time-out there.
   *
   * @return true if the search may go on
   */
  public boolean timeLeft() {
    return timeOut <= 0 || getRemainingTimeOut() > 1;
  }

  /**
   * Returns how many time-out checks of the model set-up share one reading of the clock: the
   * detectors check the time-out for each constraint they read. A power of two.
   *
   * @return the number of checks per reading of the clock.
   */
  public int timeOutCheckStride() {
    return 64;
  }

  /**
   * It checks whether the time-out has passed; under the virtual clock, whether the time the set-up
   * may take on the wall clock has passed ({@link #setUpDeadline()}).
   *
   * @return true if a time-out was set and it has passed.
   */
  public boolean timeOutPassed() {
    return timeOut > 0 && System.currentTimeMillis() > setUpEnd();
  }

  // the end of the time the set-up may take on the wall clock (setUpTimeOut from the start of the
  // run); under the virtual clock, for a run in turn, the end of the guard of the calling run: the
  // time-out of a run in turn is the rest of the calling run's, and wallFactor times a small rest
  // cut its set-up short on a loaded machine before its search started
  private long setUpEnd() {
    return CdclSolver.VIRTUAL_CLOCK && subRun != null ? subRun.wallEnd : startTime + setUpTimeOut();
  }

  /**
   * How many times the time-out the run may take on the wall clock under the virtual clock ({@link
   * CdclSolver#VIRTUAL_CLOCK}, system property {@code jacop.virtualClock.wallFactor}): the watchdog
   * waits as long, and building the model and the steps at the root stop there.
   */
  public static final long VIRTUAL_CLOCK_WALL_FACTOR =
      Long.getLong("jacop.virtualClock.wallFactor", 10);

  // the wall-clock milliseconds that building the model and the steps at the root before the
  // search may take: the time-out, or under the virtual clock, where the search counts its work
  // only and gets the whole time-out whenever it starts, the time the watchdog waits, so that a
  // loaded machine does not end the run before its search (celar graph11 at -t 10000 built for
  // 14 s on the wall clock and ended without a search)
  private long setUpTimeOut() {
    return CdclSolver.VIRTUAL_CLOCK ? VIRTUAL_CLOCK_WALL_FACTOR * timeOut : timeOut;
  }

  /**
   * The time, as given by {@link System#currentTimeMillis()}, at which building the model and the
   * steps at the root before the search stop: the end of the time-out, or under the virtual clock
   * that of the time the watchdog waits. At least a millisecond from now.
   *
   * @return the deadline, or 0 when there is no time-out
   */
  public long setUpDeadline() {
    if (timeOut <= 0) {
      return 0;
    }
    return Math.max(System.currentTimeMillis() + 1, setUpEnd());
  }

  /**
   * It returns the number of solutions the solver should search for.
   *
   * @return the number of solutions the search should search for.
   */
  public int getNumberSolutions() {
    return numberSolutions;
  }

  /**
   * It returns true if the interval print mode has been requested.
   *
   * @return true if the interval print mode is active, false otherwise.
   */
  public boolean getInterval() {
    return interval;
  }

  /**
   * It defines whether to run the solver. A model loaded without search keeps every constraint in
   * the loaded store: LCG, on by default, is turned off unless it was asked for.
   */
  public void doNotRunSearch() {
    this.runSearch = false;
    dropDefaultLcg();
  }

  /**
   * It returns true if the search must be run and false otherwise.
   *
   * @return true if run search, false otherwise.
   */
  public boolean runSearch() {
    return runSearch;
  }

  /**
   * It defines whether to use bound consistency.
   *
   * @return true if bound consistency prefered, false otherwise (defult).
   */
  public boolean getBoundConsistency() {
    // a proof states each explanation by unit propagation, which derives bounds, not domains
    return boundConsistency || proof != null;
  }

  /**
   * It returns precision defined in the command line.
   *
   * @return precision.
   */
  public double getPrecision() {
    return precision;
  }

  /**
   * It informs whether precision is defined.
   *
   * @return true if precision for floating point solver is defined
   */
  public boolean precision() {
    return precisionDefined;
  }

  /**
   * It defines whether Boolean constraints are translated to clauses: for the SAT solver (-sat) or
   * for the LCG solver (--lcg).
   *
   * @return true sat is used, false otherwise
   */
  public boolean useSat() {
    return useSat || lcg;
  }

  /**
   * It defines whether the model is solved with lazy clause generation.
   *
   * @return true when the model is solved with LCG: --lcg was given, or it is on by default
   */
  public boolean lcg() {
    return lcg;
  }

  /**
   * Whether the satisfaction models of -a and -n N (N &gt; 1) are solved with LCG, which enumerates
   * their solutions with blocking clauses: when --lcg is given, and by default when LCG is on by
   * default and neither -p, --proof nor --presolve is given. The property org.jacop.fz.lcgAll=off
   * turns the default off, so LCG on by default gives way to search without learning, as before. A
   * portfolio does not take all solutions of a satisfaction model: -p is then ignored, and the
   * single run enumerates as without it (search without learning applied the limit of an LDS or
   * credit annotation, which LCG ignores, and printed a few solutions where one thread printed
   * all).
   *
   * @return true when LCG solves a model with many solutions to print
   */
  public boolean lcgEnumerates() {
    return lcg
        && (lcgGiven
            || LCG_ALL
                && (threads == 1 || !Portfolio.inThread())
                && proof == null
                && presolve == Presolve.OFF);
  }

  // org.jacop.fz.lcgAll=off: LCG on by default leaves the solutions of -a and -n N to search
  private static final boolean LCG_ALL = !"off".equals(System.getProperty("org.jacop.fz.lcgAll"));

  /**
   * Turns off LCG that is on by default, for a model it does not support (float variables, more
   * than one solution of a satisfaction problem), so the model is solved as without --lcg. LCG
   * asked for with --lcg stays on; the solver reports why it ignores it.
   */
  void dropDefaultLcg() {
    if (!lcgGiven) {
      lcg = false;
    }
  }

  /**
   * Turns off LCG for a model it cannot solve before the model is built, so that the model is built
   * and solved exactly as without LCG. When --lcg was given, the reason is kept for the solver to
   * report.
   *
   * @param reason why the model cannot be solved with LCG
   */
  void dropLcg(String reason) {
    if (lcg && lcgGiven) {
      lcgIgnored = reason;
    }
    lcg = false;
  }

  /**
   * Why LCG, asked for with --lcg, is not used for this model.
   *
   * @return the reason, or null when LCG is used or was not asked for
   */
  public String lcgIgnored() {
    return lcgIgnored;
  }

  /**
   * It defines whether the linear relaxation is added as a propagator (--lp).
   *
   * @return false when --lp off was given
   */
  public boolean lp() {
    // under --proof the relaxation has the linear constraints' rows only, whose combinations the
    // proof writes as pol steps
    return lp;
  }

  /**
   * The path prefix of the VeriPB proof that --proof asks for: the proof goes to prefix.pbp and the
   * OPB model it is checked against to prefix.opb.
   *
   * @return the prefix, or null without --proof
   */
  public String proof() {
    return proof;
  }

  /**
   * It defines the simplex of the linear relaxation (--lp on, sparse or lazy).
   *
   * @return the simplex
   */
  public LinearRelaxation.Simplex lpSimplex() {
    return lpSimplex;
  }

  /**
   * The number of threads of the parallel portfolio (-p); 1 solves the model in the calling thread.
   *
   * @return the number of threads
   */
  public int threads() {
    // --proof runs one thread, also when the proof is not written
    return proofGiven ? 1 : threads;
  }

  /** The portfolio thread this model is solved in, or null outside a portfolio. */
  Portfolio.Worker portfolioWorker() {
    return portfolioWorker;
  }

  /** Whether the model is presolved before search, and how. */
  public enum Presolve {
    /** The model is searched in the store it was loaded into. */
    OFF,
    /** Search runs on a store derived by presolve; the loaded store only receives solutions. */
    ON,
    /** As ON, but the loaded store keeps its constraints and checks every solution. */
    CHECK
  }

  /**
   * It defines whether the model is presolved before search (--presolve).
   *
   * @return the presolve mode, OFF by default
   */
  public Presolve presolve() {
    return presolve;
  }

  /**
   * It defines whether the independent components the objective does not depend on are solved
   * before search (--components); not under --proof, whose search must derive every value it fixes.
   *
   * @return true by default
   */
  public boolean components() {
    return components && proof == null;
  }

  /**
   * It defines whether presolve posts implied constraints (--presolve-implied).
   *
   * @return true if it does
   */
  public boolean presolveImplied() {
    return presolveImplied;
  }

  /**
   * It defines whether the symmetries of the model are broken (--symmetry), with or without
   * presolve. By default they are, except in a model loaded for the API without search, whose store
   * keeps the constraints of the model only, and under --proof, whose lex-leader constraints are
   * not in the model the proof is checked against.
   *
   * @return true by default
   */
  public boolean symmetry() {
    if (!symmetry || proof != null) {
      return false;
    }
    if (symmetryGiven || presolve != Presolve.OFF) {
      return true;
    }
    return runSearch && !"presolve".equals(System.getProperty("jacop.symmetry"));
  }

  /**
   * It defines whether presolve may use dual reductions (--presolve-dual); they run only when the
   * search wants one solution or an optimum.
   *
   * @return true unless switched off
   */
  public boolean presolveDual() {
    return presolveDual;
  }

  /**
   * It defines the most rounds of presolve rules (--presolve-rounds).
   *
   * @return the most rounds, {@link Derivation#DEFAULT_ROUNDS} by default
   */
  public int presolveRounds() {
    return presolveRounds;
  }

  /**
   * It defines the costliest timing class of presolve rules to run (--presolve-level).
   *
   * @return the class, {@link Rule.Timing#EXHAUSTIVE} by default
   */
  public Rule.Timing presolveLevel() {
    return presolveLevel;
  }

  /**
   * It defines the share of the variables a round of presolve rules must change to go back to the
   * fast rules (--presolve-abort).
   *
   * @return the share, {@link Derivation#DEFAULT_ABORT_FACTOR} by default
   */
  public double presolveAbort() {
    return presolveAbort;
  }

  /**
   * It defines when lazy clause generation presolves the root again at a restart
   * (--presolve-restart).
   *
   * @return the share of the integer variables learnt as root facts since the last time, 0 (off) by
   *     default
   */
  public double presolveRestart() {
    return presolveRestart;
  }

  /**
   * It defines the time the rounds of presolve rules may take (--presolve-time).
   *
   * @return the time in milliseconds, or -1 for the default (a twentieth of the time limit)
   */
  public long presolveTime() {
    return presolveTime;
  }

  /**
   * It defines whether presolve replaces small groups of constraints by tables
   * (--presolve-tabling).
   *
   * @return true if presolve tabulates, false by default
   */
  public boolean presolveTabling() {
    return presolveTabling;
  }

  /**
   * It defines what presolve probes at the root (--presolve-probe).
   *
   * @return the probing mode, SAC by default
   */
  public Probing.Mode probe() {
    return probe;
  }

  /**
   * It defines the time root probing may take (--presolve-probe-budget).
   *
   * @return the budget in milliseconds, 1000 by default
   */
  public long probeBudget() {
    return probeBudget;
  }

  /** Sat is used. */
  public void setSat() {
    useSat = true;
  }

  /**
   * It defines whether to use debug information print-out.
   *
   * @return true if debugging information is printed, false otherwise
   */
  public boolean debug() {
    return debug;
  }

  /**
   * It defines whether search annotation can be ignored.
   *
   * @return true if search annotation can be ignored
   */
  public boolean freeSearch() {
    return freeSearch;
  }

  /**
   * It defines whether a model without search annotation is solved with free search, as with -f
   * (default), or by labelling its variables in input order (--default-search input).
   *
   * @return true if a model without search annotation is solved with free search
   */
  public boolean freeSearchWithoutAnnotation() {
    return freeSearchWithoutAnnotation;
  }

  /**
   * It defines whether free search uses the FreeSearch engine instead of chained depth-first
   * searches.
   *
   * @return true if free search uses the FreeSearch engine.
   */
  public boolean newFreeSearchEngine() {
    return newFreeSearchEngine;
  }

  /**
   * Returns a setting of the new free search engine given with --free-config.
   *
   * @param key the setting.
   * @param defaultValue the value when the setting is not given.
   * @return the value of the setting.
   */
  public String freeConfig(String key, String defaultValue) {
    return freeConfig.getOrDefault(key, defaultValue);
  }

  /**
   * Returns whether a restart strategy was given with --restart.
   *
   * @return true if --restart was given.
   */
  public boolean restartGiven() {
    return restartGiven;
  }

  public String getOutputFilename() {
    return outputFilename;
  }

  public float getDecay() {
    return decay;
  }

  /**
   * It defines wheter additional search should use output variables only (false, default). or
   * should try to collect all non introduced variables (true).
   *
   * @return additional search should use output variables only (false, default). or should try to
   *     collect all non introduced variables (true)
   */
  public boolean complementarySearch() {
    return complementarySearch;
  }

  public RestartType getRestartType() {
    return restartType;
  }

  public double getRestartBase() {
    return base;
  }

  public int getRestartScale() {
    return scale;
  }

  public int getRestartLimit() {
    return restartLimit;
  }

  /** Restart strategy types for search. */
  public enum RestartType {
    NONE,
    CONSTANT,
    LINEAR,
    LUBY,
    GEOMETRIC
  }
}
