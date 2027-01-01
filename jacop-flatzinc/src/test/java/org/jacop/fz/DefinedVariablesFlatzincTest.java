/*
 * DefinedVariablesFlatzincTest.java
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
 * that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license
 * terms is in accordance with Section 7 of GNU Affero General Public
 * License version 3.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz;

import static org.assertj.core.api.Assertions.assertThat;

import java.io.IOException;
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import org.jacop.core.Var;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * The variables that defines_var annotations name, which large neighbourhood search leaves out of
 * its neighbourhoods. MiniZinc defines the integer copy of a Boolean by bool2int; the front end
 * merges that copy into the Boolean, and the Boolean must not count as defined for it.
 */
class DefinedVariablesFlatzincTest {

  @TempDir Path dir;

  @Test
  void theBooleanOfBool2intIsNotDefinedByIt() throws IOException {
    Path model = dir.resolve("bool2int.fzn");
    Files.writeString(
        model,
        """
        var bool: b :: output_var;
        var bool: c :: is_defined_var :: output_var;
        var 0..1: i :: is_defined_var;
        var 0..1: x :: output_var;
        constraint bool2int(b, i) :: defines_var(i);
        constraint bool_not(b, c) :: defines_var(c);
        constraint int_le(i, x);
        solve satisfy;
        """);
    Tables tables = load(model);
    Var b = tables.getVariable("b");
    Var c = tables.getVariable("c");
    assertThat(tables.getVariable("i")).isSameAs(b);
    assertThat(tables.definedVariables).doesNotContain(b);
    assertThat(tables.definedVariables).contains(c);
  }

  // XCSP 2023 WordDesign1: b -> x != y is int_lin_ne_imp with defines_var(b), yet x != y leaves b
  // free; free search must not put b after the letters (Solve.definedLast)
  @Test
  void theBooleanOfAHalfReificationIsOnlyHalfDefined() throws IOException {
    Path model = dir.resolve("imp.fzn");
    Files.writeString(
        model,
        """
        var 0..3: x :: output_var;
        var 0..3: y :: output_var;
        var bool: b :: is_defined_var :: output_var;
        var bool: r :: is_defined_var :: output_var;
        constraint int_lin_ne_imp([1,-1], [x,y], 0, b) :: defines_var(b);
        constraint int_lin_ne_reif([1,-1], [x,y], 1, r) :: defines_var(r);
        solve satisfy;
        """);
    Tables tables = load(model);
    Var b = tables.getVariable("b");
    Var r = tables.getVariable("r");
    assertThat(tables.definedVariables).contains(b, r);
    assertThat(tables.halfDefinedVariables).containsExactly(b);
    assertThat(tables.definedLastVariables()).contains(r).doesNotContain(b);
  }

  // MiniZinc Challenge 2012 amaze: the Booleans b <-> x = c and b <-> x != c are value literals of
  // the cells, and free search branches on them with the cells, also under a search annotation
  // (Solve.definedLast: on x alone amaze 2012-03-29 took 250,000 nodes instead of 4,000)
  @Test
  void valueLiteralsAreNotLeftLast() throws IOException {
    Path model = dir.resolve("literals.fzn");
    Files.writeString(
        model,
        """
        var 0..3: x :: output_var;
        var 0..3: y :: output_var;
        var bool: e :: is_defined_var :: output_var;
        var bool: f :: is_defined_var :: output_var;
        var bool: n :: is_defined_var :: output_var;
        var bool: m :: is_defined_var :: output_var;
        var bool: r :: is_defined_var :: output_var;
        constraint int_eq_reif(x, 1, e) :: defines_var(e);
        constraint int_eq_reif(x, 2, f) :: defines_var(f);
        constraint int_ne_reif(0, y, n) :: defines_var(n);
        constraint int_eq_reif(y, 3, m) :: defines_var(m);
        constraint int_eq_reif(x, y, r) :: defines_var(r);
        solve :: int_search([x,y], input_order, indomain_min, complete) satisfy;
        """);
    Tables tables = load(model);
    Var e = tables.getVariable("e");
    Var f = tables.getVariable("f");
    Var n = tables.getVariable("n");
    Var m = tables.getVariable("m");
    Var r = tables.getVariable("r");
    assertThat(tables.definedVariables).contains(e, f, n, m, r);
    assertThat(tables.valueLiterals).containsExactly(e, f, n, m);
    assertThat(tables.definedLastVariables()).containsExactly(r);
  }

  // XCSP 2024 RotatingWorkforce2-100-00: the lone literal x = 0 of each shift variable stays last
  // (12 s, 74 s with the 700 literals first); XCSP 2023 Slant-07: the literals i = 0 and i = 1 of a
  // 0/1 integer i stay last (no answer in 240 s with them first)
  @Test
  void loneLiteralsAndLiteralsOfZeroOneVariablesStayLast() throws IOException {
    Path model = dir.resolve("literals-last.fzn");
    Files.writeString(
        model,
        """
        var 0..3: x :: output_var;
        var bool: b :: output_var;
        var 0..1: i :: is_defined_var;
        var bool: e :: is_defined_var :: output_var;
        var bool: z :: is_defined_var :: output_var;
        var bool: o :: is_defined_var :: output_var;
        constraint int_eq_reif(x, 0, e) :: defines_var(e);
        constraint bool2int(b, i) :: defines_var(i);
        constraint int_eq_reif(i, 0, z) :: defines_var(z);
        constraint int_eq_reif(i, 1, o) :: defines_var(o);
        solve satisfy;
        """);
    Tables tables = load(model);
    Var e = tables.getVariable("e");
    Var z = tables.getVariable("z");
    Var o = tables.getVariable("o");
    assertThat(tables.valueLiterals).containsExactly(e, z, o);
    assertThat(tables.definedLastVariables()).contains(e, z, o);
  }

  // MiniZinc Challenge 2026 atp-stage2: under a search annotation the b of int_eq_imp are value
  // choices of the annotated variables and stay after them (Solve.definedLast)
  @Test
  void underASearchAnnotationHalfDefinedBooleansStayLast() throws IOException {
    Path model = dir.resolve("imp-annotated.fzn");
    Files.writeString(
        model,
        """
        var 0..3: x :: output_var;
        var bool: b :: is_defined_var :: output_var;
        constraint int_eq_imp(x, 2, b) :: defines_var(b);
        solve :: int_search([x], input_order, indomain_min, complete) satisfy;
        """);
    Tables tables = load(model);
    Var b = tables.getVariable("b");
    assertThat(tables.halfDefinedVariables).containsExactly(b);
    assertThat(tables.definedLastVariables()).contains(b);
  }

  // XCSP 2026 BACPj (500 courses, 100 periods) has no defines_var annotations: free search
  // branched on the loads and found no solution in 240 s, on the bins it finds one in 9 s
  @Test
  void theLoadsOfABinPackingAreDefinedByIt() throws IOException {
    Path model = dir.resolve("loads.fzn");
    Files.writeString(
        model,
        """
        predicate jacop_bin_packing(array [int] of var int: bin, array [int] of var int: cap,
            array [int] of int: w, int: min_bin);
        var 1..2: x1 :: output_var;
        var 1..2: x2 :: output_var;
        var 1..2: x3 :: output_var;
        var 0..9: l1 :: output_var;
        var 0..9: l2 :: output_var;
        constraint jacop_bin_packing([x1, x2, x3], [l1, l2], [2, 3, 4], 1);
        solve minimize l1;
        """);
    Tables tables = load(model);
    assertThat(tables.definedVariables)
        .contains(tables.getVariable("l1"), tables.getVariable("l2"))
        .doesNotContain(tables.getVariable("x1"), tables.getVariable("x2"));

    // a search annotation names what to branch on: the loads stay as they are
    Path annotated = dir.resolve("loads-annotated.fzn");
    Files.writeString(
        annotated,
        Files.readString(model)
            .replace(
                "solve minimize l1;",
                "solve :: int_search([x1, x2, x3], input_order, indomain_min, complete)"
                    + " minimize l1;"));
    Tables withAnnotation = load(annotated);
    assertThat(withAnnotation.definedVariables)
        .doesNotContain(withAnnotation.getVariable("l1"), withAnnotation.getVariable("l2"));
  }

  private static Tables load(Path model) {
    PrintStream out = System.out;
    try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {model.toString()});
      loader.load();
      return loader.getTables();
    } finally {
      System.setOut(out);
    }
  }

  // city-position city-5-06 has 8 decision variables that no constraint defines: neighbourhoods
  // over every variable (the rule of jacop #642 for fewer than 16) proved its optimum twice as
  // slowly under -f; only a model of one or two roots (pattern-set-mining) takes every variable
  @Test
  void neighbourhoodsKeepToAFewRoots() {
    assertThat(Solve.lnsKeepsIndependent(8)).isTrue();
    assertThat(Solve.lnsKeepsIndependent(3)).isTrue();
    assertThat(Solve.lnsKeepsIndependent(2)).isFalse();
    assertThat(Solve.lnsKeepsIndependent(1)).isFalse();
  }
}
