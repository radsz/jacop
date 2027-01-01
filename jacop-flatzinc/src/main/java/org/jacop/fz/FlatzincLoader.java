/*
 * FlatzincLoader.java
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
import org.jacop.core.FailException;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.SelectChoicePoint;

/**
 * An executable to parse the flatzinc file and create the JaCoP model.
 *
 * @author Krzysztof Kuchcinki
 * @version 5.0
 */
public class FlatzincLoader {

  final Options opt;

  Parser parser;

  /**
   * It parses the provided file and parsing parameters and creates the JaCoP model.
   *
   * @param args parameters describing the flatzinc file containing the problem to be solved as well
   *     as options for problem solving.
   */
  public FlatzincLoader(String[] args) {

    opt = new Options(args);
    opt.doNotRunSearch();
  }

  /**
   * Loads and parses the flatzinc model without running the search. A model that fails or does not
   * parse is reported by a line on the standard output; the accessors return null then.
   *
   * @throws IllegalArgumentException if the model file is not found.
   */
  public void load() {

    if (opt.getVerbose()) {
      IO.println("%% Flatzinc2JaCoP: compiling and executing " + opt.getFileName());
    }

    // a file that is not found ends the caller's load, not the JVM
    FileInputStream file = opt.openFile();
    if (file == null) {
      throw new IllegalArgumentException("File " + opt.getFileName() + " not found");
    }
    parser = new Parser(file);
    parser.setOptions(opt);

    try {

      parser.model();

    } catch (FailException _) {
      IO.println(
          parser.getTables().failureMayComeFromNarrowing()
              ? "=====UNKNOWN====="
              : "=====UNSATISFIABLE====="); // "*** Evaluation of model resulted in fail.");
    } catch (ParseException | TokenMgrError e) {
      IO.println("%% Parser exception " + e);
    } catch (ArrayIndexOutOfBoundsException e) {
      IO.println("%% JaCoP internal error. Array out of bound exception " + e);
      if (e.getStackTrace().length > 0) {
        IO.println("%%\t" + e.getStackTrace()[0]);
      }
    } catch (OutOfMemoryError _) {
      IO.println("%% Out of memory error; consider option -Xmx... for JVM");
    } catch (StackOverflowError _) {
      IO.println("%% Stack overflow exception error; consider option -Xss... for JVM");
    }
  }

  /**
   * Returns the constraint store.
   *
   * @return the constraint store
   */
  public Store getStore() {
    return parser.store;
  }

  /**
   * Returns the depth first search object.
   *
   * @return the depth first search
   */
  @SuppressWarnings("unchecked")
  public DepthFirstSearch<Var> getDfs() {
    return parser.solver.flatzincDfs;
  }

  /**
   * Returns the select choice point for variable selection.
   *
   * @return the select choice point
   */
  @SuppressWarnings("unchecked")
  public SelectChoicePoint<Var> getSelectChoicePoint() {
    return parser.solver.flatzincVariableSelection;
  }

  /**
   * Returns the cost variable.
   *
   * @return the cost variable
   */
  public Var getCost() {
    return parser.solver.flatzincCost;
  }

  /**
   * Returns the solve object.
   *
   * @return the solve object
   */
  @SuppressWarnings("unchecked")
  public Solve<Var> getSolve() {
    return parser.solver;
  }

  /**
   * Returns the tables containing variable definitions.
   *
   * @return the tables
   */
  public Tables getTables() {
    return parser.dict;
  }

  /**
   * Returns the search item.
   *
   * @return the search item
   */
  public SearchItem<Var> getSearch() {
    return getSolve().getSearch();
  }

  /**
   * Returns the options.
   *
   * @return the options
   */
  public Options getOptions() {
    return opt;
  }
}
