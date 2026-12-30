/*
 * SolverStack.java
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

import com.sun.management.HotSpotDiagnosticMXBean;
import java.io.IOException;
import java.lang.management.ManagementFactory;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.function.IntSupplier;

/**
 * The stack of the threads that parse and solve a model. The search takes a stack frame per
 * decision of a left branch (DepthFirstSearch.label), about 400 bytes, so a model with a few
 * thousand decision variables overflowed the stack the JVM gives a thread without {@code -Xss} (1
 * MB on 64-bit Linux): 5000 int_le_imp under {@code java -cp ... org.jacop.fz.Fz2jacop -t 600000},
 * whose search without learning before LCG dived 2600 levels within its slice of a second. The
 * scripts start the JVM with {@code -Xss100M}, but a plain {@code java} did not have it. The
 * command line and each thread of a portfolio therefore solve in a thread made here, with {@link
 * #STACK_MB} MB (some 250,000 decision levels, also in the interpreter), {@link
 * #portfolioBytes(int)} for a thread of a portfolio, or the {@code -Xss} given when it is larger. A
 * thread's stack is reserved address space, of which only the pages used take memory. When such a
 * thread cannot start, the calling thread solves on its own stack.
 */
public final class SolverStack {

  /** Stack of a solver thread in MB, as -Xss100M of the fzn-jacop launcher. */
  static final long STACK_MB = Long.getLong("org.jacop.fz.stackMB", 100);

  /**
   * Stack of a thread of a portfolio in MB, less than {@link #STACK_MB} since up to 17 threads take
   * it at once: their stacks are reserved address space, and under a limit of it (ulimit -v) 17
   * stacks of 100 MB took the room the JVM needed. 32 MB take some 80,000 decision levels.
   */
  static final long PORTFOLIO_STACK_MB = Long.getLong("org.jacop.fz.portfolioStackMB", 32);

  /**
   * Stack in MB that the threads of a portfolio take together, that of 17 threads of {@link
   * #PORTFOLIO_STACK_MB} MB: a portfolio of fewer threads gives each its share, up to {@link
   * #STACK_MB} MB, so that a search deep enough for the command line's stack is so in a thread of a
   * small portfolio too. A small portfolio thus reserves more than its threads took at {@link
   * #PORTFOLIO_STACK_MB} MB (two threads 200 MB, not 64 MB), though never more than 17 such
   * threads. Under a limit of address space (ulimit -v) the threads take {@link
   * #PORTFOLIO_STACK_MB} MB, and a thread that cannot start with its share starts with {@link
   * #PORTFOLIO_STACK_MB} MB ({@link #startPortfolio}).
   */
  static final long PORTFOLIO_STACKS_MB =
      Long.getLong("org.jacop.fz.portfolioStacksMB", 17 * PORTFOLIO_STACK_MB);

  private SolverStack() {}

  /**
   * Returns the stack size of a solver thread: {@link #STACK_MB} MB, or the stack of the JVM's
   * threads ({@code -Xss}) when that is larger.
   *
   * @return the stack size in bytes
   */
  static long bytes() {
    return bytes(STACK_MB);
  }

  /**
   * Returns the stack size of a thread of a portfolio of the given number of threads: its share of
   * {@link #PORTFOLIO_STACKS_MB} within {@link #PORTFOLIO_STACK_MB} and {@link #STACK_MB} MB, or
   * the stack of the JVM's threads ({@code -Xss}) when that is larger.
   *
   * @param threads the number of threads of the portfolio
   * @return the stack size in bytes
   */
  static long portfolioBytes(int threads) {
    long share = PORTFOLIO_STACKS_MB / Math.max(1, threads);
    return bytes(Math.max(PORTFOLIO_STACK_MB, Math.min(STACK_MB, share)));
  }

  private static long bytes(long megabytes) {
    return Math.max(megabytes << 20, jvmThreadStackBytes());
  }

  // -Xss or -XX:ThreadStackSize, in KB; 0 where the JVM does not tell (a native image)
  private static long jvmThreadStackBytes() {
    try {
      HotSpotDiagnosticMXBean vm =
          ManagementFactory.getPlatformMXBean(HotSpotDiagnosticMXBean.class);
      return Long.parseLong(vm.getVMOption("ThreadStackSize").getValue()) << 10;
    } catch (RuntimeException | LinkageError _) {
      return 0;
    }
  }

  // test hook: when set, a solver thread fails to start, as under a limit of memory or threads
  static volatile boolean failStartForTest;

  /**
   * The thread starts of one run, the run of the command line or one in process ({@link
   * Fz2jacop#callMain}) with its portfolio: once a solver thread of the run could not start, its
   * later threads are not tried, since each try takes address space the threads already running may
   * need and prints a warning of the JVM. A later run of the same JVM tries again: its threads are
   * not those of the run before, which have ended, and a failure of a start (out of memory for the
   * moment) once disabled the solver threads of every later model of the JVM.
   */
  static final class Starts {
    // set once a solver thread of the run could not start
    volatile boolean startFailed;

    // set once a thread of a portfolio of the run could not start with more than
    // PORTFOLIO_STACK_MB MB: the later ones start with PORTFOLIO_STACK_MB MB at once
    volatile boolean shareFailed;
  }

  // the starts of the run whose task the current thread runs (call), unset outside such a task
  private static final ThreadLocal<Starts> RUN = new ThreadLocal<>();

  /**
   * Returns the starts of the run of the current thread: those of the task of {@link #call} it
   * runs, or new ones for a run that starts here.
   *
   * @return the starts of the run
   */
  static Starts runStarts() {
    Starts run = RUN.get();
    return run == null ? new Starts() : run;
  }

  // test hook: a thread with a larger stack than this fails to start, as under a limit of memory
  static volatile long maxStartBytesForTest = Long.MAX_VALUE;

  /**
   * Runs a task in a thread named main with the stack of a solver thread and waits for it, as if
   * the calling thread ran it: an exception or error of the task is thrown again here, and an
   * interrupt of the calling thread is passed on to the task. When the thread cannot be started
   * (out of memory or threads), the calling thread runs the task, with its own stack.
   *
   * @param task the task, such as a run of the command line
   * @return what the task returned
   */
  public static int call(IntSupplier task) {
    return call(task, "main", bytes());
  }

  /**
   * Runs a task in a thread with the given stack and waits for it, as {@link #call(IntSupplier)}.
   *
   * @param task the task
   * @param name the name of the thread
   * @param stackBytes the stack size of the thread
   * @return what the task returned
   */
  static int call(IntSupplier task, String name, long stackBytes) {
    int[] result = new int[1];
    Throwable[] thrown = new Throwable[1];
    Starts run = runStarts();
    Thread solver =
        start(
            run,
            () -> {
              RUN.set(run);
              try {
                result[0] = task.getAsInt();
              } catch (RuntimeException | Error e) {
                thrown[0] = e;
              }
            },
            name,
            stackBytes);
    if (solver == null) {
      // the task has not run: an error of the task itself is caught in the thread above
      return runIn(run, task);
    }
    joinPassingInterrupts(solver);
    rethrow(thrown[0]);
    return result[0];
  }

  // runs the task in the calling thread as a task of the run
  private static int runIn(Starts run, IntSupplier task) {
    Starts outer = RUN.get();
    RUN.set(run);
    try {
      return task.getAsInt();
    } finally {
      if (outer == null) {
        RUN.remove();
      } else {
        RUN.set(outer);
      }
    }
  }

  /**
   * Starts a thread of a run with the given stack.
   *
   * @param run the starts of the run
   * @param body what the thread runs
   * @param name the name of the thread
   * @param stackBytes the stack size of the thread
   * @return the started thread, or null when it could not be made or started ("unable to create
   *     native thread" under ulimit -v, or a heap too full for the thread object), and after such a
   *     failure in the run
   */
  static Thread start(Starts run, Runnable body, String name, long stackBytes) {
    if (failStartForTest || run.startFailed) {
      return null;
    }
    try {
      Thread solver = newThread(body, name, stackBytes);
      solver.start();
      return solver;
    } catch (OutOfMemoryError _) {
      run.startFailed = true;
      return null;
    }
  }

  /**
   * Starts a thread of a portfolio of the given number of threads with {@link #portfolioBytes(int)}
   * of stack; when it cannot start with more than {@link #PORTFOLIO_STACK_MB} MB (under a limit of
   * address space, ulimit -v), it is started with {@link #PORTFOLIO_STACK_MB} MB, the stack it had
   * before the share, as {@link #start}.
   *
   * @param run the starts of the run of the portfolio
   * @param body the task of the thread
   * @param name the name of the thread
   * @param threads the number of threads of the portfolio
   * @return the thread, or null when it could not start
   */
  static Thread startPortfolio(Starts run, Runnable body, String name, int threads) {
    return startWithFallback(run, body, name, portfolioBytes(threads), bytes(PORTFOLIO_STACK_MB));
  }

  // starts a thread of a run with share bytes of stack, or with fallback bytes under a limit of
  // address space or once a thread of the run could not start with more than fallback
  static Thread startWithFallback(
      Starts run, Runnable body, String name, long share, long fallback) {
    if (share > fallback
        && !run.shareFailed
        && !failStartForTest
        && !run.startFailed
        && ADDRESS_SPACE_UNLIMITED) {
      try {
        Thread solver = newThread(body, name, share);
        solver.start();
        return solver;
      } catch (OutOfMemoryError _) {
        run.shareFailed = true;
      }
    }
    return start(run, body, name, fallback);
  }

  // whether the address space of the process is unlimited (no ulimit -v), as Linux tells in
  // /proc/self/limits; true where it does not tell. Under a limit a thread of a portfolio takes
  // PORTFOLIO_STACK_MB MB at once: a failed start prints a warning of the JVM on the output
  static final boolean ADDRESS_SPACE_UNLIMITED =
      addressSpaceUnlimited(Path.of("/proc/self/limits"));

  static boolean addressSpaceUnlimited(Path limits) {
    try {
      for (String line : Files.readAllLines(limits)) {
        if (line.startsWith("Max address space")) {
          return line.substring("Max address space".length()).strip().startsWith("unlimited");
        }
      }
    } catch (IOException | RuntimeException _) {
      // no such file (not Linux): no limit known
    }
    return true;
  }

  private static Thread newThread(Runnable body, String name, long stackBytes) {
    if (stackBytes > maxStartBytesForTest) {
      throw new OutOfMemoryError("unable to create native thread (test)");
    }
    return new Thread(null, body, name, stackBytes);
  }

  private static void joinPassingInterrupts(Thread solver) {
    boolean interrupted = false;
    while (true) {
      try {
        solver.join();
        break;
      } catch (InterruptedException _) {
        interrupted = true;
        solver.interrupt();
      }
    }
    if (interrupted) {
      Thread.currentThread().interrupt();
    }
  }

  private static void rethrow(Throwable thrown) {
    if (thrown instanceof RuntimeException e) {
      throw e;
    }
    if (thrown instanceof Error e) {
      throw e;
    }
  }
}
