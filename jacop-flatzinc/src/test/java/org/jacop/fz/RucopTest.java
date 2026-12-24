/*
 * DefinedLastFlatzincTest.java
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

import static org.jacop.fz.FlatzincJvm.PLAIN;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/**
 * Tests what JaCoP holds for rucop, its port to Rust: the predicates rucop_*, and the output of
 * {@link org.jacop.core.RucopTrace}, whose format the golden files of rucop have.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class RucopTest {

  private static final String PIGEONS =
      """
      array [1..3] of var 1..2: x :: output_array([1..3]);
      constraint int_ne(x[1],x[2]);
      constraint int_ne(x[2],x[3]);
      constraint int_ne(x[1],x[3]);
      solve :: int_search(x,input_order,indomain_min,complete) satisfy;
      """;

  private static final String LINEAR =
      """
      array [1..5] of var 0..9: x :: output_array([1..5]);
      constraint int_lin_eq([13,17,19,23,29],x,300);
      constraint int_lin_eq([31,-7,11,-5,3],x,140);
      constraint int_lin_ne([1,1,-1],[x[1],x[2],x[3]],0);
      solve :: int_search(x,input_order,indomain_min,complete) satisfy;
      """;

  @TempDir Path tmp;

  private int solutions(String model) throws Exception {
    List<String> options = new ArrayList<>(PLAIN);
    options.add("-a");
    String out = FlatzincJvm.run(tmp, model, List.of(), options);
    assertTrue(out.contains("=========="), out);
    return out.split("----------", -1).length - 1;
  }

  /** The solutions of x and y in 1..3 for a table, or without its rows for a conflict table. */
  @ParameterizedTest
  @CsvSource(
      delimiter = ';',
      value = {
        "rucop_simple_table([x,y],[1,2,2,3,3,1]); 3",
        "rucop_extensional_support_str([x,y],[1,2,2,3,3,1]); 3",
        "rucop_mdd_table([x,y],[1,2,2,3,3,1]); 3",
        "rucop_extensional_conflict_va([x,y],[1,2,2,3,3,1]); 6",
        "rucop_nogood([x,y],[1,2]); 8",
        // the same table for both halves
        "rucop_mdd_reuse([x,y,y,x],[1,2,2,3,3,1,2,1]); 2",
        // no two consecutive values 1
        "rucop_mdd_regular([x,y],2,3,[2,1,0,0,1,0],1,[1,2],0); 3",
        "rucop_mdd_regular([x,y],2,3,[2,1,0,0,1,0],1,[1,2],1); 3"
      })
  void tables(String constraint, int expected) throws Exception {
    assertEquals(
        expected,
        solutions(
            """
            var 1..3: x :: output_var;
            var 1..3: y :: output_var;
            constraint %s;
            solve :: int_search([x,y],input_order,indomain_min,complete) satisfy;
            """
                .formatted(constraint)));
  }

  /** A box of 2 by 1 and one of 1 by 1 in a row of 4: 4 of the 9 placements do not overlap. */
  @ParameterizedTest
  @CsvSource(
      delimiter = ';',
      value = {
        "rucop_diffn_decomposed([x,y],[z,z],[2,1],[1,1]); 4",
        "rucop_disjoint([x,y],[z,z],[2,1],[1,1],0); 4",
        "rucop_diff2([x,y],[z,z],[2,1],[1,1],1); 4",
        "rucop_diff2_exclusive([x,y],[z,z],[2,1],[1,1],[1,2]); 9",
        "rucop_disjoint_conditional([x,y],[z,z],[2,1],[1,1],[1,2],[c],0); 13"
      })
  void boxes(String constraint, int expected) throws Exception {
    boolean conditional = constraint.contains("[c]");
    assertEquals(
        expected,
        solutions(
            """
            var 0..2: x :: output_var;
            var 0..2: y :: output_var;
            var 0..0: z;
            var 0..%d: c :: output_var;
            constraint %s;
            solve :: int_search([x,y,c],input_order,indomain_min,complete) satisfy;
            """
                .formatted(conditional ? 1 : 0, constraint)));
  }

  /** The solutions of a set s and x and y in 1..3; mode 0 poses a constraint, 1 its negation. */
  @ParameterizedTest
  @CsvSource(
      delimiter = ';',
      value = {
        "rucop_ain_s(s,1..2,0,0,true); 4",
        "rucop_ain_s(s,1..2,0,1,true); 4",
        "rucop_ain_s(s,1..2,1,0,true); 3",
        "rucop_sin_a({1},s,0,0,true); 4",
        "rucop_card_a(s,0..1); 4"
      })
  void sets(String constraint, int expected) throws Exception {
    assertEquals(
        expected,
        solutions(
            """
            var set of 1..3: s :: output_var;
            constraint %s;
            solve :: set_search([s],input_order,indomain_min,complete) satisfy;
            """
                .formatted(constraint)));
  }

  /** The set of x and y is s. */
  @ParameterizedTest
  @CsvSource(
      delimiter = ';',
      value = {"rucop_match(s,[x,y]); 3", "rucop_xeq_a(x,s,0,true); 9"})
  void setsOfIntegers(String constraint, int expected) throws Exception {
    assertEquals(
        expected,
        solutions(
            """
            var set of 1..3: s :: output_var;
            var 1..3: x :: output_var;
            var 1..3: y :: output_var;
            constraint %s;
            solve :: seq_search([int_search([x,y],input_order,indomain_min,complete),
              set_search([s],input_order,indomain_min,complete)]) satisfy;
            """
                .formatted(constraint)));
  }

  /** The constraint on y = 2 * x + 1 narrows x. */
  @Test
  void affineView() throws Exception {
    assertEquals(
        3,
        solutions(
            """
            var 0..3: x :: output_var;
            var 0..10: y;
            constraint rucop_affine_view(y,x,2,1);
            constraint int_le(y,5);
            solve :: int_search([x],input_order,indomain_min,complete) satisfy;
            """));
  }

  /** A unit box in an area of 3 by 3 with a hole in the middle. */
  @Test
  void geostWithHoles() throws Exception {
    String model =
        """
        array [1..2] of int: size = [1,1];
        array [1..2] of int: offset = [0,0];
        array [1..1] of set of int: shape = [{1}];
        var 0..2: x :: output_var;
        var 0..2: y :: output_var;
        var 1..1: k;
        constraint %s;
        solve :: int_search([x,y],input_order,indomain_min,complete) satisfy;
        """;
    String arguments = "(2,size,offset,shape,[x,y],[k],[0,0],[3,3]";
    assertEquals(9, solutions(model.formatted("jacop_geost_bb" + arguments + ")")));
    assertEquals(8, solutions(model.formatted("rucop_geost_bb_holes" + arguments + ",[1,1,1,1])")));
  }

  private String trace(String model, String properties, List<String> options) throws Exception {
    List<String> all = new ArrayList<>();
    if (!properties.isEmpty()) {
      for (String p : properties.split(" ")) {
        all.add("-Drucop." + p);
      }
    }
    return FlatzincJvm.run(tmp, model, all, options)
        .lines()
        .filter(l -> l.startsWith("%% ") && !l.contains("time") || l.startsWith("CENSUS"))
        .collect(Collectors.joining("\n"));
  }

  @Test
  void nothingIsPrintedByDefault() throws Exception {
    assertEquals("", trace(PIGEONS, "", PLAIN));
    assertEquals("", trace(LINEAR, "", List.of()));
  }

  @Test
  void callsPerClass() throws Exception {
    assertEquals(
        "%% rucop_calls SatWrapper=1\n%% rucop_calls XneqY=9", trace(PIGEONS, "calls=true", PLAIN));
  }

  @Test
  void census() throws Exception {
    assertEquals(
        "CENSUS\tSatWrapper\t1\nCENSUS\tXneqY\t3\nCENSUS_DONE",
        trace(PIGEONS, "census=true", PLAIN));
  }

  /** The first of the two failures: each line names constraints by the order of their posting. */
  @Test
  void propagation() throws Exception {
    String out = trace(PIGEONS, "trace=true traceDom=true", PLAIN);
    assertTrue(
        out.startsWith(
            """
            %% CALL 0 XneqY #1
            %% CALL 0 SatWrapper #0
            %% CALL 0 XneqY #2
            %% CALL 0 XneqY #3
            %% LIST x[0] 0: #3 #1 | 1
            %% CALL 2 XneqY #3
            %% LIST x[2] 0: #3 #2 | 2
            %% ENTAIL 2 #3
            %% CALL 2 XneqY #1
            """),
        out);
  }

  @Test
  void nodeLimit() throws Exception {
    String all = PIGEONS.replace("constraint int_ne(x[1],x[3]);", "").replace("1..2: x", "1..9: x");
    List<String> options = new ArrayList<>(PLAIN);
    options.add("-a");
    String out = FlatzincJvm.run(tmp, all, List.of("-Drucop.nodesOut=5"), options);
    assertTrue(out.contains("nodes=6\n"), out);
  }

  /** No two consecutive values 1 among ten variables: the calls suffice for the probe to end. */
  @Test
  void engineOfLayeredGraph() throws Exception {
    String model =
        """
        array [1..10] of var 1..3: x :: output_array([1..10]);
        constraint jacop_regular(x,2,3,[2,1,1,0,1,1],1,1..2,1);
        solve :: int_search(x,input_order,indomain_min,complete) satisfy;
        """;
    List<String> options = new ArrayList<>(PLAIN);
    options.add("-a");
    String out =
        FlatzincJvm.run(
            tmp, model, List.of("-Drucop.engine=true", "-Djacop.virtualClock=true"), options);
    assertEquals(1, out.split("%% rucop_engine calls=", -1).length - 1);
  }

  @Test
  void atomsWithoutLearning() throws Exception {
    String out = trace(LINEAR, "atoms=true", List.of("--lcg", "off"));
    assertTrue(out.contains("%% ATOM "), out);
  }

  /** The variables of the model that are still open, and the probes at the root. */
  @Test
  void ranksOfImpactTies() throws Exception {
    String out =
        FlatzincJvm.run(
            tmp,
            LINEAR,
            List.of("-Drucop.impactTies=true", "-Djacop.lcg.impactTies=true"),
            List.of());
    assertTrue(out.contains("%% TIE 1 x[0] "), out);
    assertTrue(out.contains("%% TIE probes="), out);
  }

  @Test
  void countersOfLearning() throws Exception {
    assertEquals(
        """
        %% rucop_lcg status=20 conflicts=2 decisions=2 propagations=32 restarts=0 \
        bound_literals=11 equality_literals=0 reasons=5 reason_literals=11 solutions=0
        %% rucop_expl LinearInt 5 0 6 2 0 4 0 0
        %% rucop_expl SumInt 0 0 0 1 0 6 0 0""",
        trace(LINEAR, "lcgPlain=true", List.of()));
  }

  @Test
  void learningPrintsItsSteps() throws Exception {
    String out =
        trace(
            LINEAR,
            "atoms=true dec=true lits=true solves=true expl=true enc=true lcgStats=true"
                + " storeOrder=true",
            List.of());
    for (String tag :
        List.of("ATOM", "LIT", "ENC", "DEC", "S0", "S1", "S2", "CONF", "EXPL", "SOLVE")) {
      assertTrue(out.contains("%% " + tag + " "), tag + "\n" + out);
    }
    assertTrue(out.contains("%% rucop_lcg main status=20 "), out);
  }

  @Test
  void freeSearchPrintsItsSteps() throws Exception {
    String out = trace(LINEAR, "fs=true", List.of("-f", "--lcg", "off"));
    assertTrue(out.startsWith("%% FS L "), out);
    assertTrue(out.contains("%% FS F LinearInt#"), out);
  }
}
