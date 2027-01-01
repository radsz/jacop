/*
 * PortFindingsFlatzincTest.java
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

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

/**
 * Wrong answers and errors found while porting JaCoP to Rust (rucop), one small model each, as in
 * the issues that reported them.
 */
@Timeout(60)
class PortFindingsFlatzincTest {

  @TempDir Path tmp;

  private static final String SCENARIO_CHANCE =
      "predicate jacop_scenario_chance(array [int] of var int: x,array [int] of int: a,"
          + "array [int] of int: b,array [int] of int: prob,int: den,int: alpha,"
          + "array [int] of var bool: ok);\n";

  private String run(String model, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8).replace("\r\n", "\n");
  }

  private static long stat(String out, String name) {
    Matcher m = Pattern.compile("%%%mzn-stat: " + name + "=([0-9,]+)").matcher(out);
    assertTrue(m.find(), name + " in\n" + out);
    return Long.parseLong(m.group(1).replace(",", ""));
  }

  /** A tree or path over a graph without nodes has no root: unsatisfiable, not an error (#1043). */
  @Test
  void treesOverAnEmptyGraphAreUnsatisfiable() throws IOException {
    String[] constraints = {
      "jacop_tree([],[],r,[],[],1)",
      "jacop_dtree([],[],r,[],[],1)",
      "jacop_path([],[],r,r,[],[],1)",
      "jacop_steiner([],[],[],[],[],r,1)"
    };
    for (String c : constraints) {
      String out =
          run(
              "var 1..3: r :: output_var;\nconstraint " + c + ";\nsolve satisfy;\n",
              "--lcg",
              "off");
      assertTrue(out.contains("=====UNSATISFIABLE====="), c + ":\n" + out);
      assertFalse(out.contains("Error"), c + ":\n" + out);
    }
  }

  /** -n 1 on a model without search variables threw NumberSolutionsReached (#1050). */
  @Test
  void numberOfSolutionsOnATrivialModel() throws IOException {
    String out = run("solve satisfy;\n", "-n", "1");
    assertTrue(out.contains("----------"), out);
  }

  /**
   * Objective presolve contracted the disjunction that defines the objective into z = z, and the
   * search printed x = 1, y = 3, z = 1 (#1055).
   */
  @Test
  void objectiveContractionKeepsTheDefinitionOfTheObjective() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        var bool: bx;
        var bool: by;
        var bool: r;
        var 0..1: z :: output_var;
        constraint int_eq_reif(x,2,bx);
        constraint int_eq_reif(y,2,by);
        constraint jacop_alldiff([x,y]);
        constraint array_bool_or([bx,by],r);
        constraint bool2int(r,z);
        solve :: int_search([x,y],input_order,indomain_max,complete) maximize z;
        """;
    String out = run(model, "--lcg", "off");
    assertTrue(out.contains("z = 1;") && out.contains("=========="), out);
    Matcher x = Pattern.compile("x = (\\d);").matcher(out);
    Matcher y = Pattern.compile("y = (\\d);").matcher(out);
    while (x.find() && y.find()) {
      assertTrue(x.group(1).equals("2") || y.group(1).equals("2"), out);
    }
  }

  /**
   * ScenarioChance gave dual presolve the two directions swapped, which made a satisfiable model
   * unsatisfiable (#1023).
   */
  @Test
  void scenarioChanceDirectionsUnderDualPresolve() throws IOException {
    String model =
        SCENARIO_CHANCE
            + """
            array [1..0] of var bool: none = [];
            var 0..5: x1 :: output_var;
            var 0..5: x2 :: output_var;
            var 0..5: x3 :: output_var;
            constraint int_lin_le([-1,-1],[x1,x2],-3);
            constraint jacop_scenario_chance([x1,x2,x3],[1,1,1,1,2,1],[6,7],[1,1],2,2,none);
            solve maximize x3;
            """;
    String out = run(model, "--presolve", "on");
    assertTrue(out.contains("x3 = 3;") && out.contains("=========="), out);
  }

  /** The same indicator for two scenarios, also the constant true twice, was rejected (#1024). */
  @Test
  void scenarioChanceWithARepeatedIndicator() throws IOException {
    for (String ok : new String[] {"[true,true]", "[b,b]"}) {
      String model =
          SCENARIO_CHANCE
              + "var 0..5: x :: output_var;\n"
              + "var bool: b :: output_var;\n"
              + "constraint jacop_scenario_chance([x],[1,1],[3,4],[1,1],2,1,"
              + ok
              + ");\n"
              + "solve maximize x;\n";
      String out = run(model);
      assertFalse(out.contains("Error"), ok + ":\n" + out);
      // the indicators hold both scenarios, x <= 3 and x <= 4
      assertTrue(out.contains("x = 3;") && out.contains("=========="), ok + ":\n" + out);
    }
  }

  /**
   * Geost kept a box of side 0 strictly inside another box at y = 0, or lost it with y fixed to 0,
   * depending on the domains (#1053).
   */
  @Test
  void geostBoxWithASideOfLengthZero() throws IOException {
    String model =
        """
        predicate jacop_geost(int: k,array [int] of int: rect_size,array [int] of int: rect_offset,array [int] of set of int: shape,array [int] of var int: x,array [int] of var int: kind);
        array [1..4] of int: size = [3,0,1,2];
        array [1..4] of int: offset = [0,1,2,0];
        array [1..1] of set of int: shape = [{1,2}];
        var 0..1: y :: output_var;
        constraint jacop_geost(2,size,offset,shape,[2,y,1,0],[1,1]);
        solve satisfy;
        """;
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-a", "--lcg", lcg);
      assertFalse(out.contains("y = 0;"), out);
      assertTrue(out.contains("y = 1;") && out.contains("=========="), out);
    }
  }

  /**
   * After presolve, the copies of the variables that table variable elimination joined out of the
   * model were searched again: c0_3 was split for every solution, 9 nodes instead of 6 (#1046).
   */
  @Test
  void eliminatedTableVariablesAreNotSearchedAfterPresolve() throws IOException {
    String model =
        """
        var 0..4: c0_0;
        var 0..3: c0_1;
        var 0..4: c0_2;
        var 0..4: c0_3 :: output_var;
        var 0..4: c0_4;
        var 0..5: c0_5;
        var 0..3: c1_0;
        var 0..3: c1_1;
        var 0..3: c1_5;
        var 0..4: c2_0;
        var 0..5: c2_5;
        var 0..30: obj;
        constraint jacop_table_int([c0_1,c0_2],[1,0,1,1,1,5,4,0,4,1,4,5,5,5]);
        constraint jacop_array_var_int_element_nonshifted(c0_2,[0,4,5,3,1,4],c0_3,0);
        constraint jacop_short_table_int([c0_3,c0_4],[1,3,1,1,-1,4,2,1],-1);
        constraint jacop_array_var_int_element_nonshifted(c1_0,[4,2,3,5,4,5],c1_1,0);
        solve :: int_search([c0_0,c0_5,c1_0,c1_5,c2_0,c2_5],input_order,indomain_max,complete) minimize obj;
        """;
    String out = run(model, "--presolve", "on", "--lcg", "off", "--lp", "off", "-s", "-a");
    assertTrue(out.contains("c0_3 = 0;") && out.contains("=========="), out);
    assertEquals(6, stat(out, "nodes"), out);
  }
}
