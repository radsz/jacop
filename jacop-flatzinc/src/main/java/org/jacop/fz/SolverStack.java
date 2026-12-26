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
import java.lang.management.ManagementFactory;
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
 * #PORTFOLIO_STACK_MB} MB for a thread of a portfolio, or the {@code -Xss} given when it is larger.
 * A thread's stack is reserved address space, of which only the pages used take memory. When such a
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
   * Returns the stack size of a thread of a portfolio: {@link #PORTFOLIO_STACK_MB} MB, or the stack
   * of the JVM's threads ({@code -Xss}) when that is larger.
   *
   * @return the stack size in bytes
   */
  static long portfolioBytes() {
    return bytes(PORTFOLIO_STACK_MB);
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

  // set once a solver thread could not start: the later ones are not tried, since each try takes
  // address space the threads already running may need and prints a warning of the JVM
  private static volatile boolean startFailed;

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
    Thread solver =
        start(
            () -> {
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
      return task.getAsInt();
    }
    joinPassingInterrupts(solver);
    rethrow(thrown[0]);
    return result[0];
  }

  /**
   * Starts a thread with the given stack.
   *
   * @param body what the thread runs
   * @param name the name of the thread
   * @param stackBytes the stack size of the thread
   * @return the started thread, or null when it could not be made or started ("unable to create
   *     native thread" under ulimit -v, or a heap too full for the thread object), and after such a
   *     failure
   */
  static Thread start(Runnable body, String name, long stackBytes) {
    if (failStartForTest || startFailed) {
      return null;
    }
    try {
      Thread solver = new Thread(null, body, name, stackBytes);
      solver.start();
      return solver;
    } catch (OutOfMemoryError _) {
      startFailed = true;
      return null;
    }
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
