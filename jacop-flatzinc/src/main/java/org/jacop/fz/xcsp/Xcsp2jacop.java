/*
 * Xcsp2jacop.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2008 Krzysztof Kuchcinski and Radoslaw Szymanek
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
 * preservation of specified reasonable legal notices and author attributions
 * in material modified versions of this work.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz.xcsp;

import java.io.BufferedInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.TimeUnit;
import org.jacop.fz.Fz2jacop;
import org.jacop.fz.Options;
import org.jacop.fz.SolverStack;
import org.jacop.jasat.cdcl.CdclSolver;

/**
 * Solves an XCSP3 instance with JaCoP and prints the answer in the format of the XCSP3 competition.
 * The instance is read by {@link XcspReader}, written as FlatZinc and solved by JaCoP's FlatZinc
 * front end with the given options.
 *
 * <p>Usage: {@code java -cp jacop.jar org.jacop.fz.xcsp.Xcsp2jacop [FlatZinc options]
 * instance.xml}. {@code --fzn FILE} keeps the FlatZinc model in FILE; {@code --fzn-only} stops
 * after writing it. An optimisation problem runs with {@code -a}, so that each better solution
 * prints an {@code o} line.
 */
public final class Xcsp2jacop {

  private Xcsp2jacop() {}

  /**
   * Runs the solver.
   *
   * @param args the FlatZinc options, then the XCSP3 file
   */
  public static void main(String[] args) {
    watchdog = true;
    System.exit(SolverStack.call(() -> run(args)));
  }

  // a run from the command line answers by its time limit, whatever the solver is doing then
  private static boolean watchdog;

  // the output filter, once solving starts; the watchdog prints its last solution
  private static volatile XcspOutput current;

  /** Margin after the time limit (-t, from the start of the run) before the watchdog answers. */
  private static final long WATCHDOG_MARGIN_MS =
      Long.getLong("org.jacop.fz.xcsp.watchdogMargin", 1000);

  private static Thread startWatchdog(PrintStream stdout, long deadlineNanos) {
    long deadline = wallDeadline(deadlineNanos);
    Thread w =
        new Thread(
            () -> {
              try {
                long wait;
                while ((wait = (deadline - System.nanoTime()) / 1_000_000) > 0) {
                  Thread.sleep(wait);
                }
              } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                return;
              }
              XcspOutput f = current;
              if (f != null) {
                f.finish();
              } else {
                stdout.println("c time limit reached before solving started");
                stdout.println("s UNKNOWN");
              }
              stdout.flush();
              Runtime.getRuntime().halt(0);
            },
            "xcsp-watchdog");
    w.setDaemon(true);
    w.start();
    return w;
  }

  /**
   * When the watchdog answers: at the deadline, or under the virtual clock, where the search counts
   * its work and may take longer than the time limit on the wall clock, {@link
   * Options#VIRTUAL_CLOCK_WALL_FACTOR} times as late, as the watchdog of the FlatZinc front end.
   *
   * @param deadlineNanos the time limit and its margin, as given by {@link System#nanoTime()}
   * @return the time the watchdog answers, as given by {@link System#nanoTime()}
   */
  static long wallDeadline(long deadlineNanos) {
    if (!CdclSolver.VIRTUAL_CLOCK) {
      return deadlineNanos;
    }
    long now = System.nanoTime();
    return now + Options.VIRTUAL_CLOCK_WALL_FACTOR * Math.max(0, deadlineNanos - now);
  }

  /**
   * Runs the solver without exiting the JVM.
   *
   * @param args the FlatZinc options, then the XCSP3 file
   * @return the exit status
   */
  @SuppressWarnings("java:S106") // stdout is the interface of a competition solver
  public static int run(String[] args) {
    PrintStream stdout = System.out;
    if (args.length == 0) {
      stdout.println("c usage: Xcsp2jacop [FlatZinc options] instance.xml");
      return 1;
    }
    long t0 = System.nanoTime();
    // --name=value and the last of several time-outs, as the FlatZinc options are read
    String[] given = Options.splitValues(args);
    String file = given[given.length - 1];
    List<String> fzArgs = new ArrayList<>();
    Path keep = null;
    boolean only = false;
    String timeOut = null;
    for (int i = 0; i < given.length - 1; i++) {
      switch (given[i]) {
        case "--fzn" -> {
          if (i + 2 < given.length) {
            keep = Path.of(given[++i]);
          } else {
            // without its file name: the instance would be read and written over
            stdout.println("c option --fzn: no file name before the instance " + file);
            stdout.println("c usage: Xcsp2jacop [FlatZinc options] instance.xml");
            return 1;
          }
        }
        case "--fzn-only" -> only = true;
        case "-t", "--time-out" -> {
          if (i + 2 < given.length) {
            timeOut = given[++i];
          } else {
            fzArgs.add(given[i]); // without its value: the options report it
          }
        }
        default -> fzArgs.add(given[i]);
      }
    }
    long limit = 0;
    if (timeOut != null) {
      try {
        limit = Long.parseLong(timeOut);
      } catch (NumberFormatException _) {
        // not a number: the options report it
      }
      if (limit <= 0) {
        // the options read it, or report it
        fzArgs.add("-t");
        fzArgs.add(timeOut);
      }
    }
    Thread dog =
        watchdog && limit > 0
            ? startWatchdog(stdout, t0 + (limit + WATCHDOG_MARGIN_MS) * 1_000_000)
            : null;
    try {
      return run(stdout, t0, file, fzArgs, keep, only, limit);
    } finally {
      if (dog != null) {
        dog.interrupt();
      }
    }
  }

  private static int run(
      PrintStream stdout,
      long t0,
      String file,
      List<String> fzArgs,
      Path keep,
      boolean only,
      long limit) {
    Path fzn;
    XcspReader reader = null;
    try {
      Path dir = workDirectory(keep);
      reader = new XcspReader(dir);
      read(reader, file);
      fzn = keep != null ? keep : Files.createTempFile(dir, "xcsp", ".fzn");
      Outputs outputs = outputs(reader);
      String solve = solveItem(reader);
      reader.m.write(fzn, outputs.decls, solve);
      stdout.println(
          "c XCSP3 read in "
              + (System.nanoTime() - t0) / 1_000_000
              + " ms: "
              + reader.m.vars.size()
              + " FlatZinc variables, "
              + reader.m.constraintCount()
              + " constraints");
      stdout.flush();
      if (only) {
        return 0;
      }
      XcspOutput filter =
          new XcspOutput(
              stdout,
              reader.objective != null,
              outputs.ids,
              outputs.slots,
              outputs.symbols,
              reader.objective != null ? reader.objective.name : null);
      filter.clipped = reader.m.clipped;
      if (reader.m.clipped) {
        stdout.println(
            "c domains cut to JaCoP's integer range: no UNSATISFIABLE or OPTIMUM claims");
      }
      PrintStream filtered = new PrintStream(filter, true, java.nio.charset.StandardCharsets.UTF_8);
      Thread hook = new Thread(filter::finish);
      Runtime.getRuntime().addShutdownHook(hook);
      System.setOut(filtered);
      current = filter;
      solverArguments(fzArgs, reader.objective != null, t0, limit);
      fzArgs.add(fzn.toAbsolutePath().toString());
      int status;
      try {
        status = new Fz2jacop().callMain(fzArgs.toArray(new String[0]));
      } finally {
        filtered.flush();
        System.setOut(stdout);
        filter.finish();
        current = null;
        Runtime.getRuntime().removeShutdownHook(hook);
        if (keep == null) {
          Files.deleteIfExists(fzn);
        }
      }
      return status;
    } catch (XcspException e) {
      stdout.println("c " + e.getMessage());
      stdout.println("s UNSUPPORTED");
      return 1;
    } catch (IOException e) {
      stdout.println("c " + e);
      stdout.println("s UNKNOWN");
      return 1;
    } catch (OutOfMemoryError e) {
      stdout.println("c out of memory while reading the instance");
      stdout.println("s UNKNOWN");
      return 1;
    } finally {
      if (reader != null) {
        // the temporary files of a model never written, as when reading stopped
        reader.m.discard();
      }
    }
  }

  // the directory of the FlatZinc model: that of the file to keep, else the temporary directory
  private static Path workDirectory(Path keep) {
    return keep != null && keep.toAbsolutePath().getParent() != null
        ? keep.toAbsolutePath().getParent()
        : Path.of(System.getProperty("java.io.tmpdir"));
  }

  // reads the instance into the reader; an input that xz could not read reports its status
  private static void read(XcspReader reader, String file) throws IOException {
    try (InputStream in = open(file)) {
      try {
        reader.read(in);
      } catch (XcspException e) {
        // the end of an input that xz could not read, rather than an unsupported instance
        xzStatus(in, false);
        throw e;
      } catch (ArithmeticException
          | IllegalArgumentException
          | IllegalStateException
          | IndexOutOfBoundsException
          | NullPointerException e) {
        // an overflow or a malformed construct the reader does not check: no status line
        // otherwise
        xzStatus(in, false);
        throw new XcspException("cannot read the instance: " + e);
      }
      xzStatus(in, true);
    }
  }

  // the solve item of the FlatZinc model; the objective becomes an output variable
  private static String solveItem(XcspReader reader) {
    if (reader.objective == null) {
      return "solve satisfy;";
    }
    reader.m.outputVars.add(reader.objective);
    return "solve " + (reader.minimize ? "minimize " : "maximize ") + reader.objective.name + ";";
  }

  // adds -a for an optimisation and the time limit to the arguments of the FlatZinc solver
  private static void solverArguments(
      List<String> fzArgs, boolean optimisation, long t0, long limit) {
    // -a in any of its forms: read twice, it reports a number of solutions (-n) never given
    if (optimisation
        && !fzArgs.contains("-a")
        && !fzArgs.contains("--all")
        && !fzArgs.contains("--all-solutions")) {
      fzArgs.add(0, "-a");
    }
    if (limit > 0) {
      fzArgs.add("-t");
      fzArgs.add(Long.toString(solverTimeOut(t0, limit)));
    }
  }

  /**
   * The time-out of the FlatZinc solver: the time limit runs from the start, reading included;
   * under the virtual clock, where the search counts its work and gets the whole time-out whenever
   * it starts, the whole limit, so that the time it took to read the instance on the wall clock
   * does not change the run.
   *
   * @param t0 the start of the run, as given by {@link System#nanoTime()}
   * @param limit the time limit in milliseconds
   * @return the time-out in milliseconds, at least 1
   */
  static long solverTimeOut(long t0, long limit) {
    if (CdclSolver.VIRTUAL_CLOCK) {
      return limit;
    }
    long left = limit - (System.nanoTime() - t0) / 1_000_000;
    return Math.max(1, left);
  }

  // the xz program: the property org.jacop.fz.xcsp.xz, else the first of the fixed system paths
  private static String xz() throws IOException {
    String given = System.getProperty("org.jacop.fz.xcsp.xz");
    if (given != null) {
      return given;
    }
    for (String p :
        new String[] {"/usr/bin/xz", "/bin/xz", "/usr/local/bin/xz", "/opt/homebrew/bin/xz"}) {
      if (Files.isExecutable(Path.of(p))) {
        return p;
      }
    }
    throw new IOException(
        "xz not found in /usr/bin, /bin, /usr/local/bin or /opt/homebrew/bin; set -Dorg.jacop.fz.xcsp.xz");
  }

  // the output of xz, with the process that writes it
  private static final class XzInput extends BufferedInputStream {
    final Process process;

    XzInput(Process process) {
      super(process.getInputStream(), 1 << 16);
      this.process = process;
    }
  }

  /**
   * Throws an IOException when xz failed: a file it could not find or read to its end.
   *
   * @param in the input of the instance
   * @param read whether the instance was read to its end, so xz has ended or is ending
   */
  private static void xzStatus(InputStream in, boolean read) throws IOException {
    if (!(in instanceof XzInput xz)) {
      return;
    }
    try {
      boolean ended;
      if (read) {
        // the reader read the input to its end
        ended = xz.process.waitFor(10, TimeUnit.SECONDS);
      } else {
        // xz may still be writing the rest of an instance whose reading stopped
        ended = xz.process.waitFor(100, TimeUnit.MILLISECONDS);
      }
      if (ended && xz.process.exitValue() != 0) {
        throw new IOException("xz failed with exit status " + xz.process.exitValue());
      }
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
    }
  }

  // the instance, uncompressed by xz when its name ends with .lzma or .xz
  private static InputStream open(String file) throws IOException {
    if (file.endsWith(".lzma") || file.endsWith(".xz")) {
      Process p =
          new ProcessBuilder(xz(), "-dc", file)
              .redirectError(ProcessBuilder.Redirect.INHERIT)
              .start();
      return new XzInput(p);
    }
    return new BufferedInputStream(Files.newInputStream(Path.of(file)), 1 << 16);
  }

  private record Outputs(
      List<String> decls,
      List<String> ids,
      List<XcspOutput.Slot> slots,
      Map<Integer, String[]> symbols) {}

  // output annotations: an array per XCSP3 array of one kind, a variable otherwise
  private static Outputs outputs(XcspReader r) {
    List<String> decls = new ArrayList<>();
    List<String> ids = new ArrayList<>();
    List<XcspOutput.Slot> slots = new ArrayList<>();
    Map<Integer, String[]> symbols = new HashMap<>();
    String[] symbolTable = r.symbolTable();
    int arrays = 0;
    for (XcspReader.Declared d : r.declared) {
      if (d.array() == null) {
        if (r.symbolic.containsKey(d.var())) {
          symbols.put(ids.size(), symbolTable);
        }
        ids.add(d.id());
        slots.add(new XcspOutput.Slot(d.var().name, 0));
        r.m.outputVars.add(d.var());
        continue;
      }
      XcspReader.ArrayOfVars a = d.array();
      List<FznVar> cells = new ArrayList<>();
      List<String> cellIds = new ArrayList<>();
      for (int i = 0; i < a.cells.length; i++) {
        if (a.cells[i] != null) {
          cells.add(a.cells[i]);
          cellIds.add(a.cellId(i));
        }
      }
      if (cells.isEmpty()) {
        continue;
      }
      boolean allBool = cells.stream().allMatch(x -> x.bool);
      boolean noBool = cells.stream().noneMatch(x -> x.bool);
      if (allBool || noBool) {
        String name = r.m.reserve("XCSP_ARRAY_" + arrays++ + "_");
        StringBuilder s = new StringBuilder("array [1..");
        s.append(cells.size())
            .append("] of var ")
            .append(allBool ? "bool" : "int")
            .append(": ")
            .append(name);
        s.append(":: output_array([1..").append(cells.size()).append("]) = [");
        for (int i = 0; i < cells.size(); i++) {
          if (i > 0) {
            s.append(',');
          }
          s.append(cells.get(i).name);
        }
        decls.add(s.append("];").toString());
        for (int i = 0; i < cells.size(); i++) {
          if (r.symbolic.containsKey(cells.get(i))) {
            symbols.put(ids.size(), symbolTable);
          }
          ids.add(cellIds.get(i));
          slots.add(new XcspOutput.Slot(name, i));
        }
      } else {
        for (int i = 0; i < cells.size(); i++) {
          ids.add(cellIds.get(i));
          slots.add(new XcspOutput.Slot(cells.get(i).name, 0));
          r.m.outputVars.add(cells.get(i));
        }
      }
    }
    return new Outputs(decls, ids, slots, symbols);
  }

  static String[] copy(String[] a) {
    return Arrays.copyOf(a, a.length);
  }
}
