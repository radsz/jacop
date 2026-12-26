/*
 * Goals.java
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

import java.io.IOException;
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.ByteBuffer;
import java.nio.channels.SeekableByteChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.PosixFilePermission;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.ArrayList;
import java.util.EnumSet;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.search.MultiObjective;
import org.jacop.search.MultiObjective.Status;
import org.jacop.search.MultiObjective.Subproblem;

/**
 * Several objectives of a FlatZinc model, given by an annotation of its solve item: MiniZinc's
 * {@code goal_hierarchy([...])} (std/experimental.mzn) asks for the lexicographic optimum and
 * JaCoP's {@code pareto([...])} (jacop.mzn) for the Pareto front. Their goals are {@code
 * min_goal(x)}, {@code int_min_goal(x)}, {@code max_goal(x)}, {@code int_max_goal(x)} for an
 * integer x and {@code sat_goal(b)} for a Boolean b, which is better true.
 *
 * <pre>
 * solve :: goal_hierarchy([int_min_goal(cost), max_goal(quality)]) satisfy;
 * solve :: pareto([min_goal(cost), min_goal(time)]) satisfy;
 * </pre>
 *
 * <p>{@link MultiObjective} splits the problem into single-objective subproblems. Each one is the
 * model with its bounds and exclusions as constraints and {@code minimize} or {@code maximize} of
 * one goal, solved by the front end as any model (with free search, lazy clause generation,
 * presolve or a portfolio when the options ask for it) in this JVM. Every goal is copied into a new
 * output variable, so the values of the goals can be read from the printed solutions, and those
 * lines are removed again before the solutions are printed.
 *
 * <p>For lexicographic optimisation the output is that of an optimisation: the best solution (with
 * -a, each solution better than the one before) and {@code ==========} when it is optimal. For the
 * Pareto front each point is printed as soon as it is proven, followed by {@code ==========} when
 * the front is complete. At a time-out the best solution not yet proven optimal is printed last.
 * With -n the run stops after that many solutions, without a status line, as for one objective.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
@SuppressWarnings("java:S106") // stdout is the interface of a FlatZinc solver
final class Goals implements MultiObjective.Subsolver<String> {

  /** The kind of a goal. */
  private enum Kind {
    MIN,
    MAX,
    SAT
  }

  /** A goal: its kind and the FlatZinc expression of the objective. */
  private record Goal(Kind kind, String expression) {}

  private static final String HIERARCHY = "goal_hierarchy";
  private static final String PARETO_ANNOTATION = "pareto";

  /**
   * The prefix of the output variables the goals are copied into, unless an identifier of the model
   * holds it.
   */
  static final String PREFIX = "X_JACOP_GOAL_";

  private static final String COMPLETE = "==========";
  private static final String UNSATISFIABLE = "=====UNSATISFIABLE=====";
  private static final String UNKNOWN = "=====UNKNOWN=====";
  private static final String TIME_OUT = "%% =====TIME-OUT=====";

  /** How much of the end of the model is read first to look for a goal annotation. */
  private static final int TAIL = 1 << 20;

  // the start of a solve item after the end of an item
  private static final Pattern SOLVE_ITEM = Pattern.compile(";\\s*solve\\b");

  private static final Pattern GOAL = Pattern.compile("(\\w+)\\s*\\(([^()]*)\\)");
  private static final Pattern DECIMAL = Pattern.compile("\\d\\.\\d");
  private static final Pattern IDENTIFIER = Pattern.compile("[A-Za-z][A-Za-z0-9_]*");

  private final Options options;
  private final String[] args;
  private final boolean pareto;
  private final List<Goal> goals;
  // the model up to the solve item, and the annotations of the solve item without the goals
  private final String declarations;
  private final String constraints;
  private final String annotations;
  // the prefix of the variables of the goals, which no identifier of the model contains: a model
  // variable with the name of a goal variable was declared again, so that its constraints held
  // for the goal, and it was left out of the output
  private final String prefix;
  private final Pattern goalValue;

  // the standard output when the run started (the watchdog's on the command line)
  private PrintStream out = System.out;
  private final Set<String> comments = new HashSet<>();
  private final Map<String, Long> statistics = new LinkedHashMap<>();
  private String error;
  // the most solutions to print (option -n), and how many the listener printed
  private final int limit;
  private int printed;
  // whether the output file of option -o was written
  private boolean written;
  // the last solution of a subproblem, until it is printed; whether the answer is out (guarded by
  // out, which the watchdog holds when it prints)
  private volatile String kept;
  private boolean answered;
  private volatile MultiObjective<String> mo;
  private long start;

  // under the virtual clock, the milliseconds of the time-out that the subproblems solved so far
  // spent ({@link #charge})
  private long virtualSpent;

  // under the virtual clock, the last subproblem until it is charged
  private Options.SubRun lastRun;

  private Goals(
      Options options,
      String[] args,
      boolean pareto,
      List<Goal> goals,
      String declarations,
      String constraints,
      String annotations,
      String prefix) {
    this.options = options;
    this.args = args;
    this.pareto = pareto;
    this.goals = goals;
    this.declarations = declarations;
    this.constraints = constraints;
    this.annotations = annotations;
    this.prefix = prefix;
    this.goalValue = Pattern.compile("^" + prefix + "(\\d+)_\\s*=\\s*(-?\\d+)\\s*;$");
    int n = options.getNumberSolutions();
    this.limit = n > 0 ? n : Integer.MAX_VALUE;
  }

  /**
   * Reads the goals of the model of the options.
   *
   * @param options the options
   * @param args the command line arguments
   * @return the goals, or null when the solve item has no goal annotation that JaCoP supports (a
   *     goal JaCoP cannot optimise is reported on stderr and the model is solved without goals)
   */
  static Goals of(Options options, String[] args) {
    Path file = Path.of(options.getFileName());
    String model;
    try {
      // a space or a comment may stand between the name of the annotation and its parenthesis
      if (!mayHaveGoals(file)) {
        return null;
      }
      model = Files.readString(file, StandardCharsets.ISO_8859_1);
    } catch (IOException _) {
      // the front end reports a model it cannot read
      return null;
    }
    return parse(options, args, model);
  }

  // whether the solve item may hold a goal annotation: the end of the model is read back to the
  // start of its solve item, which a long search annotation can put more than TAIL from the end
  private static boolean mayHaveGoals(Path file) throws IOException {
    long size = Files.size(file);
    for (long length = TAIL; ; length *= 2) {
      String tail = tail(file, length);
      if (tail.contains(HIERARCHY) || tail.contains(PARETO_ANNOTATION)) {
        return true;
      }
      if (length >= size || SOLVE_ITEM.matcher(tail).find()) {
        return false;
      }
    }
  }

  private static String tail(Path file, long maxLength) throws IOException {
    try (SeekableByteChannel c = Files.newByteChannel(file)) {
      long size = c.size();
      int length = (int) Math.min(size, Math.min(maxLength, Integer.MAX_VALUE - 8L));
      c.position(size - length);
      ByteBuffer b = ByteBuffer.allocate(length);
      while (b.hasRemaining() && c.read(b) >= 0) {
        // reads until the end
      }
      return new String(b.array(), 0, b.position(), StandardCharsets.ISO_8859_1);
    }
  }

  private static Goals parse(Options options, String[] args, String model) {
    // the items as the parser reads them: an item need not start a line, and a comment may stand
    // anywhere between two tokens, even inside the goal list
    List<String> items = FznText.items(model);
    int solve = -1;
    for (int i = 0; i < items.size(); i++) {
      if (FznText.startsWith(items.get(i), "solve")) {
        solve = i;
      }
    }
    if (solve < 0) {
      return null;
    }
    String item = items.get(solve);
    List<String> head = items.subList(0, solve);
    boolean isPareto = false;
    int at = annotation(item, HIERARCHY);
    if (at < 0) {
      at = annotation(item, PARETO_ANNOTATION);
      isPareto = true;
    }
    if (at < 0) {
      return null;
    }
    String name = isPareto ? PARETO_ANNOTATION : HIERARCHY;
    int open = item.indexOf('(', at);
    int close = closing(item, open);
    if (close < 0) {
      return null;
    }
    if (!item.endsWith("satisfy")) {
      FzConsole.printlnErr(
          "%% " + name + " is ignored: it needs a solve item with satisfy, not " + item);
      return null;
    }
    List<Goal> goals = new ArrayList<>();
    String unsupported = goals(item.substring(open + 1, close), head, goals);
    if (unsupported != null) {
      FzConsole.printlnErr("%% " + name + " is ignored: " + unsupported);
      return null;
    }
    if (goals.isEmpty()) {
      return null;
    }
    // the annotation and the "::" before it
    int from = item.lastIndexOf("::", at);
    String annotations =
        (item.substring(0, from) + item.substring(close + 1, item.length() - "satisfy".length()))
            .replaceFirst("^\\s*solve", "")
            .strip();
    StringBuilder declarations = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    for (String i : head) {
      if (!constraints.isEmpty() || FznText.startsWith(i, "constraint")) {
        constraints.append(i).append(";\n");
      } else {
        declarations.append(i).append(";\n");
      }
    }
    String prefix = PREFIX;
    while (model.contains(prefix)) {
      prefix += "X_";
    }
    return new Goals(
        options,
        args,
        isPareto,
        goals,
        declarations.toString(),
        constraints.toString(),
        annotations,
        prefix);
  }

  // the position of an annotation of the solve item, or -1
  private static int annotation(String item, String name) {
    Matcher m = Pattern.compile("::\\s*(" + name + ")\\s*\\(").matcher(item);
    return m.find() ? m.start(1) : -1;
  }

  // the position of the parenthesis that closes the one at open, or -1
  private static int closing(String s, int open) {
    int depth = 0;
    for (int i = open; i >= 0 && i < s.length(); i++) {
      char ch = s.charAt(i);
      if (ch == '(') {
        depth++;
      } else if (ch == ')' && --depth == 0) {
        return i;
      }
    }
    return -1;
  }

  /** Reads the goals of the list; returns why one is not supported, or null. */
  private static String goals(String argument, List<String> head, List<Goal> goals) {
    String list = argument.strip();
    if (!list.startsWith("[") || !list.endsWith("]")) {
      return "its argument is not a list of goals: " + list;
    }
    list = list.substring(1, list.length() - 1).strip();
    if (list.isEmpty()) {
      return null;
    }
    for (String g : split(list)) {
      Matcher m = GOAL.matcher(g.strip());
      if (!m.matches()) {
        return "goal " + g.strip() + " is not supported";
      }
      Kind kind =
          switch (m.group(1)) {
            case "min_goal", "int_min_goal" -> Kind.MIN;
            case "max_goal", "int_max_goal" -> Kind.MAX;
            case "sat_goal" -> Kind.SAT;
            default -> null;
          };
      String x = m.group(2).strip();
      if (kind == null || isFloat(x, head)) {
        return "goal " + g.strip() + " is not supported (only integer and Boolean goals are)";
      }
      goals.add(new Goal(kind, x));
    }
    return null;
  }

  // splits at the commas outside brackets
  private static List<String> split(String list) {
    List<String> parts = new ArrayList<>();
    int depth = 0;
    int from = 0;
    for (int i = 0; i < list.length(); i++) {
      char ch = list.charAt(i);
      if (ch == '(' || ch == '[') {
        depth++;
      } else if (ch == ')' || ch == ']') {
        depth--;
      } else if (ch == ',' && depth == 0) {
        parts.add(list.substring(from, i));
        from = i + 1;
      }
    }
    parts.add(list.substring(from));
    return parts;
  }

  // whether a goal is a float: a float literal or a float variable (or array of them), declared by
  // one of the items before the solve item
  private static boolean isFloat(String x, List<String> head) {
    if (x.matches("-?\\d+\\.\\d.*")) {
      return true;
    }
    Matcher id = IDENTIFIER.matcher(x);
    if (!id.lookingAt()) {
      return false;
    }
    Pattern declaration =
        Pattern.compile(
            "^(?:array\\s*\\[[^]]*]\\s*of\\s*)?var\\s+([^:;]*?):\\s*"
                + Pattern.quote(id.group())
                + "\\b");
    for (String item : head) {
      Matcher decl = declaration.matcher(item);
      if (decl.find()) {
        return decl.group(1).contains("float") || DECIMAL.matcher(decl.group(1)).find();
      }
    }
    return false;
  }

  /**
   * Solves the model for its goals and prints the result.
   *
   * @return the exit status: 0 when the model was solved, 1 when a subproblem failed with an error
   */
  int solve() {
    out = System.out;
    start = System.currentTimeMillis();
    boolean[] maximize = new boolean[goals.size()];
    for (int i = 0; i < maximize.length; i++) {
      maximize[i] = goals.get(i).kind() != Kind.MIN;
    }
    if (options.gap() >= 0) {
      print("%% --gap ignored: it is not supported for several objectives\n");
    }
    if (options.proof() != null) {
      print("%% --proof ignored: it is not supported for several objectives\n");
    }
    mo = new MultiObjective<>(this, maximize);
    boolean all = options.getAll();
    if (pareto || all) {
      mo.setSolutionListener(
          (values, solution) -> {
            synchronized (out) {
              if (printed < limit && !answered) {
                printed++;
                kept = null;
                print(solution);
                toOutputFile(solution);
              }
            }
          });
    }
    Status status = pareto ? mo.pareto() : mo.lexicographic();
    if (error != null) {
      return 1;
    }
    String best = mo.bestSolution();
    StringBuilder s = new StringBuilder();
    // option -n: the run stops at the last solution it may print, without a status, as a single
    // objective does
    switch (printed < limit ? status : null) {
      case null -> {
        // stopped at the number of solutions
      }
      case OPTIMAL -> {
        if (!pareto && !all) {
          s.append(best);
          toOutputFile(best);
        }
        s.append(COMPLETE).append('\n');
      }
      case FEASIBLE -> {
        // the solution the search stopped at is not printed yet unless it is a lexicographic one
        // printed with -a
        if (best != null && (pareto || !all)) {
          s.append(best);
          toOutputFile(best);
        }
        s.append(TIME_OUT).append('\n');
      }
      case UNSATISFIABLE -> {
        s.append(UNSATISFIABLE).append('\n');
        toOutputFile(UNSATISFIABLE);
      }
      case UNKNOWN -> s.append(UNKNOWN).append('\n').append(TIME_OUT).append('\n');
    }
    if (options.getStatistics()) {
      s.append(statistics());
    }
    synchronized (out) {
      // the run was killed or overran its time-out, and its answer is out already
      if (!answered) {
        answered = true;
        print(s.toString());
      }
    }
    return 0;
  }

  /**
   * Solves the model for its goals as {@link #solve()}, from the command line: a run killed before
   * it answers (SIGTERM at the time limit of MiniZinc or a script) prints the solution kept back
   * and {@code %% =====TIME-OUT=====}, as one objective does, and a watchdog ends a run still going
   * a grace period after its time-out.
   *
   * @param watchdogDelay the milliseconds before the watchdog fires, without its grace period
   * @param halt how the watchdog ends the run
   * @return the exit status, as {@link #solve()}
   */
  int solveOnCommandLine(long watchdogDelay, Runnable halt) {
    Thread hook =
        Thread.ofPlatform()
            .unstarted(
                () -> {
                  synchronized (out) {
                    if (answered) {
                      return;
                    }
                    if (!printKept()) {
                      print(UNKNOWN + "\n");
                    }
                    print(TIME_OUT + "\n" + (options.getStatistics() ? statistics() : ""));
                  }
                });
    boolean hooked = false;
    try {
      Runtime.getRuntime().addShutdownHook(hook);
      hooked = true;
    } catch (IllegalStateException _) {
      // the JVM is already shutting down
    }
    TimeLimitWatchdog watch = null;
    if (options.getTimeOut() > 0) {
      watch =
          TimeLimitWatchdog.start(
              watchdogDelay,
              new TimeLimitWatchdog.Report() {
                @Override
                public boolean printKeptSolution() {
                  synchronized (out) {
                    return answered || printKept();
                  }
                }

                @Override
                public void printStatistics() {
                  if (options.getStatistics()) {
                    print(statistics());
                  }
                }
              },
              halt);
    }
    try {
      return solve();
    } finally {
      if (watch != null) {
        watch.cancel();
      }
      if (hooked) {
        try {
          Runtime.getRuntime().removeShutdownHook(hook);
        } catch (IllegalStateException _) {
          // the hook is running or has run
        }
      }
    }
  }

  // the answer of a run cut short: prints the solution kept back, if any; returns whether a
  // solution was printed, now or before
  private boolean printKept() {
    synchronized (out) {
      answered = true;
      String solution = kept;
      if (solution != null && printed < limit) {
        print(solution);
        toOutputFile(solution);
        return true;
      }
      return printed > 0;
    }
  }

  // the statistics: the counts added up over the subproblems, and the time
  private String statistics() {
    StringBuilder s = new StringBuilder();
    if (mo == null) {
      // killed before the run started
      return "";
    }
    if (options.searchStatistics()) {
      s.append("%%%mzn-stat: goalSubproblems=").append(mo.subproblems()).append('\n');
    }
    synchronized (statistics) {
      for (Map.Entry<String, Long> e : statistics.entrySet()) {
        s.append("%%%mzn-stat: ").append(e.getKey()).append('=').append(e.getValue()).append('\n');
      }
    }
    if (pareto) {
      s.append("%%%mzn-stat: paretoPoints=").append(mo.front().size()).append('\n');
    } else if (mo.best() != null) {
      s.append("%%%mzn-stat: objective=").append(mo.best()[0]).append('\n');
    }
    s.append("%%%mzn-stat: solveTime=")
        .append((System.currentTimeMillis() - start) / 1000.0)
        .append("\n%%%mzn-stat-end\n");
    return s.toString();
  }

  private void print(String s) {
    out.print(s);
    out.flush();
  }

  // option -o: the solutions printed go to the file as well, the first one replacing what it held,
  // and an unsatisfiable model leaves its status there, as for one objective
  private void toOutputFile(String text) {
    String name = options.getOutputFilename();
    if (name.isEmpty()) {
      return;
    }
    try {
      Files.writeString(
          Path.of(name),
          text,
          StandardCharsets.ISO_8859_1,
          StandardOpenOption.CREATE,
          written ? StandardOpenOption.APPEND : StandardOpenOption.TRUNCATE_EXISTING);
      written = true;
    } catch (IOException e) {
      FzConsole.printlnErr("%% Failed to write output to " + name + ": " + e.getMessage());
    }
  }

  /**
   * Solves a subproblem as a FlatZinc model in this JVM.
   *
   * @param p the subproblem
   * @param solutions takes the values of the goals and the solution as printed
   * @return true when the search was complete
   */
  @Override
  public boolean solve(Subproblem p, BiConsumer<int[], String> solutions) {
    if (error != null || printed >= limit) {
      return false;
    }
    if (timeOutPassed()) {
      return false;
    }
    Path file = null;
    try {
      file = temporaryFile();
      Files.writeString(file, model(p), StandardCharsets.ISO_8859_1);
      // the last solution is kept until it is printed
      Phase phase =
          new Phase(
              (values, solution) -> {
                kept = solution;
                solutions.accept(values, solution);
              });
      int status;
      PrintStream capture = new PrintStream(phase, true, out.charset());
      System.setOut(capture);
      try {
        status = callSubsolver(arguments(file));
      } finally {
        capture.flush();
        System.setOut(out);
      }
      if (status != 0) {
        error = "subproblem " + p + " failed";
        return false;
      }
      return charge(phase.complete);
    } catch (IOException e) {
      error = e.toString();
      FzConsole.printlnErr("%% " + error);
      return false;
    } finally {
      if (file != null) {
        try {
          Files.deleteIfExists(file);
        } catch (IOException _) {
          // a temporary file left behind
        }
      }
    }
  }

  /**
   * A new temporary file for a subproblem: in the temporary directory readable and writable by its
   * owner only where the file system has POSIX permissions, otherwise next to the model.
   */
  private Path temporaryFile() throws IOException {
    if (FileSystems.getDefault().supportedFileAttributeViews().contains("posix")) {
      return Files.createTempFile(
          "jacop-goal",
          ".fzn",
          PosixFilePermissions.asFileAttribute(
              EnumSet.of(PosixFilePermission.OWNER_READ, PosixFilePermission.OWNER_WRITE)));
    }
    // without POSIX permissions (Windows) the file goes next to the model, not in a shared
    // directory
    Path dir = Path.of(options.getFileName()).toAbsolutePath().getParent();
    return Files.createTempFile(dir, "jacop-goal", ".fzn");
  }

  /**
   * The FlatZinc model of a subproblem.
   *
   * @param p the subproblem
   * @return the model
   */
  String model(Subproblem p) {
    StringBuilder vars = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    for (int i = 0; i < goals.size(); i++) {
      Goal g = goals.get(i);
      String x = goal(i);
      if (g.kind() == Kind.SAT) {
        vars.append("var 0..1: ").append(x).append(":: output_var;\n");
        cons.append("constraint bool2int(").append(g.expression()).append(',').append(x);
        cons.append(");\n");
      } else {
        // declared equal to the goal (var int: x = goal), not by a constraint: the front end then
        // knows that narrowing the copy to JaCoP's range cuts off no value of the goal, so that a
        // model failing while it is read is still unsatisfiable
        vars.append("var int: ")
            .append(x)
            .append(":: output_var = ")
            .append(g.expression())
            .append(";\n");
      }
      int lo = p.lower()[i];
      int hi = p.upper()[i];
      if (lo == hi) {
        cons.append("constraint int_eq(").append(x).append(',').append(lo).append(");\n");
      } else {
        if (lo != Integer.MIN_VALUE) {
          cons.append("constraint int_le(").append(lo).append(',').append(x).append(");\n");
        }
        if (hi != Integer.MAX_VALUE) {
          cons.append("constraint int_le(").append(x).append(',').append(hi).append(");\n");
        }
      }
    }
    for (int j = 0; j < p.excluded().size(); j++) {
      int[] point = p.excluded().get(j);
      StringBuilder clause = new StringBuilder();
      for (int i = 0; i < point.length; i++) {
        // some goal strictly better than the point
        String b = prefix + "EX_" + j + "_" + i + "_";
        vars.append("var bool: ").append(b).append(";\n");
        cons.append("constraint int_le_reif(");
        if (p.maximize()[i]) {
          cons.append((long) point[i] + 1).append(',').append(goal(i));
        } else {
          cons.append(goal(i)).append(',').append((long) point[i] - 1);
        }
        cons.append(',').append(b).append(");\n");
        clause.append(i == 0 ? "" : ",").append(b);
      }
      cons.append("constraint bool_clause([").append(clause).append("],[]);\n");
    }
    return declarations
        + vars
        + constraints
        + cons
        + "solve "
        + annotations
        + (p.maximize()[p.objective()] ? " maximize " : " minimize ")
        + goal(p.objective())
        + ";\n";
  }

  private String goal(int i) {
    return prefix + i + "_";
  }

  /**
   * Tells whether the time-out has passed before a subproblem: on the wall clock, or under the
   * virtual clock, where the wall clock only guards against a run that hangs ({@link
   * Options#timeOutPassed}), once the subproblems before spent it.
   */
  private boolean timeOutPassed() {
    return options.getTimeOut() > 0
        && (options.timeOutPassed()
            || CdclSolver.VIRTUAL_CLOCK && virtualSpent >= options.getTimeOut());
  }

  /**
   * The time-out of the next subproblem: the time left on the wall clock, or under the virtual
   * clock the time-out less the virtual time the subproblems before spent, so that a run gives its
   * subproblems the same time-outs whatever the load of the machine (on the wall clock the second
   * of two goals got -t 3113 or 3147 of 4000 from run to run, and a different solution).
   */
  private int timeLeft() {
    if (CdclSolver.VIRTUAL_CLOCK) {
      return (int) Math.max(1, options.getTimeOut() - virtualSpent);
    }
    return options.getRemainingTimeOut();
  }

  /**
   * Solves a subproblem in this thread; under the virtual clock as a run in turn ({@link
   * Options.SubRun}), whose set-up keeps the wall-clock guard of this run and whose virtual time
   * {@link #charge} reads.
   *
   * @param arguments the arguments of the subproblem
   * @return the exit status of the run
   */
  private int callSubsolver(String[] arguments) {
    if (!CdclSolver.VIRTUAL_CLOCK) {
      return new Fz2jacop().callMain(arguments);
    }
    lastRun = new Options.SubRun(options.setUpDeadline());
    return Options.solveAsSubRun(lastRun, () -> new Fz2jacop().callMain(arguments));
  }

  /**
   * Under the virtual clock adds the time the last subproblem spent of its time-out to {@link
   * #virtualSpent}: all of it when its search was not complete (it ended at its time-out, on
   * whichever of its clocks), else the virtual time it spent on its clocks, at most its time-out.
   *
   * @param complete whether the search of the subproblem was complete
   * @return complete
   */
  private boolean charge(boolean complete) {
    if (CdclSolver.VIRTUAL_CLOCK && options.getTimeOut() > 0 && lastRun != null) {
      long given = timeLeft();
      virtualSpent += complete ? Math.min(given, lastRun.spentMillis()) : given;
      lastRun = null;
    }
    return complete;
  }

  /** The arguments of a subproblem: those given, with -a and the time left. */
  private String[] arguments(Path file) {
    List<String> a = new ArrayList<>();
    // --name=value as the options read it
    String[] given = Options.splitValues(args);
    for (int i = 0; i < given.length - 1; i++) {
      switch (given[i]) {
        // --gap would stop a subproblem short of its optimum, and --proof would write the proof of
        // each subproblem in turn over the same files
        case "-t",
            "--time-out",
            "-n",
            "--num-solutions",
            "-o",
            "--outputfile",
            "--gap",
            "--proof" ->
            i++;
        case "-a", "--all", "--all-solutions" -> {
          // added below
        }
        default -> a.add(given[i]);
      }
    }
    a.add("-a");
    if (options.getTimeOut() > 0) {
      a.add("-t");
      a.add(Integer.toString(timeLeft()));
    }
    a.add(file.toString());
    return a.toArray(new String[0]);
  }

  /**
   * The output of a subproblem: its solutions go to the subsolver's caller without the lines of the
   * goal variables, its status says whether its search was complete, and its statistics add up over
   * the subproblems. Comments are printed once.
   */
  private final class Phase extends OutputStream {

    private final BiConsumer<int[], String> solutions;
    private final StringBuilder line = new StringBuilder();
    private final StringBuilder solution = new StringBuilder();
    private final int[] values = new int[goals.size()];
    boolean complete;

    Phase(BiConsumer<int[], String> solutions) {
      this.solutions = solutions;
    }

    @Override
    public void write(int b) {
      if (b == '\n') {
        line(line.toString());
        line.setLength(0);
      } else {
        line.append((char) b);
      }
    }

    @Override
    public void write(byte[] b, int off, int len) {
      for (int i = off; i < off + len; i++) {
        write(b[i] & 0xff);
      }
    }

    private void line(String l) {
      String s = l.strip();
      if (s.equals("----------")) {
        solution.append(l).append('\n');
        solutions.accept(values.clone(), solution.toString());
        solution.setLength(0);
      } else if (s.equals(COMPLETE) || s.equals(UNSATISFIABLE)) {
        complete = true;
      } else if (s.startsWith("%%%mzn-stat")) {
        statistic(s);
      } else if (s.startsWith("%")) {
        // a subproblem without a better solution often fails while it is read
        if (!s.startsWith("%% =====")
            && !s.startsWith("%% problem detected for")
            && comments.add(s)) {
          print(l + "\n");
        }
      } else if (s.startsWith(prefix)) {
        Matcher m = goalValue.matcher(s);
        if (m.matches()) {
          values[Integer.parseInt(m.group(1))] = Integer.parseInt(m.group(2));
        }
      } else if ((!s.isEmpty() || !solution.isEmpty()) && !s.startsWith("=====")) {
        solution.append(l).append('\n');
      }
    }

    // adds up the counts of the subproblems
    private void statistic(String s) {
      int eq = s.indexOf('=');
      if (eq < 0) {
        return;
      }
      String key = s.substring("%%%mzn-stat:".length(), eq).strip();
      if (!Set.of("nodes", "failures", "propagations", "restarts", "solutions").contains(key)) {
        return;
      }
      try {
        long v = Long.parseLong(s.substring(eq + 1).strip().replace(",", ""));
        synchronized (statistics) {
          statistics.merge(key, v, Long::sum);
        }
      } catch (NumberFormatException _) {
        // not a count
      }
    }
  }
}
