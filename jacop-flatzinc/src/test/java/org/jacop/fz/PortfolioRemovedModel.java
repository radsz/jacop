/*
 * PortfolioRemovedModel.java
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

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;

/**
 * Runs a portfolio whose threads read the model themselves (portfolio-one-parse=0) and start only
 * once the run has timed out, returned and its model file was deleted, for a test in a JVM of its
 * own: a thread that then read the file exited the JVM. Prints the exit status of the run and, when
 * the threads have ended, that the JVM is still alive.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class PortfolioRemovedModel {

  private PortfolioRemovedModel() {}

  /**
   * Runs the portfolio.
   *
   * @param args the model file, which is deleted
   * @throws Exception when the file cannot be deleted or the wait is interrupted
   */
  public static void main(String[] args) throws Exception {
    Path fzn = Path.of(args[0]);
    CountDownLatch release = new CountDownLatch(1);
    List<Thread> parked = new CopyOnWriteArrayList<>();
    Portfolio.workerStartForTest =
        () -> {
          parked.add(Thread.currentThread());
          try {
            release.await(30, TimeUnit.SECONDS);
          } catch (InterruptedException _) {
            Thread.currentThread().interrupt();
          }
        };
    String[] run = {"-p", "2", "-t", "500", "--free-config", "portfolio-one-parse=0", args[0]};
    int status = new Fz2jacop().callMain(run);
    Files.delete(fzn);
    System.out.println("%% status " + status);
    release.countDown();
    long deadline = System.currentTimeMillis() + 10_000;
    while (parked.size() < 2 && System.currentTimeMillis() < deadline) {
      Thread.sleep(5);
    }
    for (Thread t : parked) {
      t.join(10_000);
    }
    System.out.println("%% alive " + parked.size());
  }
}
