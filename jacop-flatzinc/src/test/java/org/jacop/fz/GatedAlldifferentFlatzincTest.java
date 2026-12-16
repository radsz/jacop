/*
 * GatedAlldifferentFlatzincTest.java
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
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

class GatedAlldifferentFlatzincTest {

  private static final String PROPERTY = "org.jacop.fz.gatedAlldifferent";

  @TempDir Path tmp;

  /**
   * A random model of items with a key f (0 for an absent item) and a value d, whose values must
   * differ when their keys are equal and present, written pair by pair as MiniZinc flattens {@code
   * f_i != 0 /\ f_j != 0 /\ f_i = f_j -> d_i != d_j}: a clause of the absence literals {@code f =
   * 0} (one of them sometimes left out), the half-reified {@code f_i != f_j} and {@code d_i !=
   * d_j}, in random order and forms. Some keys are constants, compared to the other key by {@code
   * int_ne_imp}; some keys cannot be absent, and their clauses have no absence literal.
   *
   * @param random the source of the instance.
   * @param items the number of items.
   * @param keys the largest key.
   * @param values the largest value.
   * @param present whether every item is present (keys from 1).
   * @return the FlatZinc model, to satisfy.
   */
  static String randomModel(Random random, int items, int keys, int values, boolean present) {
    StringBuilder decls = new StringBuilder("array [1..2] of int: c = [1,-1];\n");
    StringBuilder cons = new StringBuilder();
    String[] f = new String[items];
    List<String> out = new ArrayList<>();
    for (int i = 0; i < items; i++) {
      if (random.nextInt(5) == 0) {
        f[i] = String.valueOf(1 + random.nextInt(keys));
      } else {
        f[i] = "f" + i;
        int low = present || random.nextInt(3) == 0 ? 1 : 0;
        decls
            .append("var ")
            .append(low)
            .append("..")
            .append(keys)
            .append(": f")
            .append(i)
            .append(";\n");
        out.add(f[i]);
      }
      decls.append("var 0..").append(values).append(": d").append(i).append(";\n");
      out.add("d" + i);
    }
    int literals = 0;
    for (int i = 0; i < items; i++) {
      for (int j = i + 1; j < items; j++) {
        boolean ci = !f[i].startsWith("f");
        boolean cj = !f[j].startsWith("f");
        List<String> clause = new ArrayList<>();
        String b = "b" + literals++;
        decls.append("var bool: ").append(b).append(";\n");
        cons.append(
                random.nextBoolean() ? "constraint int_lin_ne_imp(" : "constraint int_lin_ne_reif(")
            .append(random.nextBoolean() ? "c" : "[1,-1]")
            .append(",[d")
            .append(i)
            .append(",d")
            .append(j)
            .append("],0,")
            .append(b)
            .append(");\n");
        clause.add(b);
        if (ci && cj) {
          if (f[i].equals(f[j])) {
            cons.append("constraint bool_clause([").append(b).append("],[]);\n");
          }
          continue;
        }
        String k = "b" + literals++;
        decls.append("var bool: ").append(k).append(";\n");
        if (ci || cj) {
          String x = ci ? f[j] : f[i];
          String v = ci ? f[i] : f[j];
          cons.append("constraint int_ne_imp(")
              .append(x)
              .append(",")
              .append(v)
              .append(",")
              .append(k)
              .append(");\n");
        } else {
          cons.append("constraint int_lin_ne_imp([1,-1],[")
              .append(f[i])
              .append(",")
              .append(f[j])
              .append("],0,")
              .append(k)
              .append(");\n");
        }
        clause.add(k);
        for (String key : new String[] {f[i], f[j]}) {
          // a key that may be absent gives its absence literal, the first one not always
          if (key.startsWith("f") && !present && (key.equals(f[j]) || random.nextBoolean())) {
            String a = "b" + literals++;
            decls.append("var bool: ").append(a).append(";\n");
            cons.append(random.nextBoolean() ? "constraint int_eq_reif(" : "constraint int_eq_imp(")
                .append(key)
                .append(",0,")
                .append(a)
                .append(");\n");
            clause.add(a);
          }
        }
        Collections.shuffle(clause, random);
        cons.append("constraint bool_clause([").append(String.join(",", clause)).append("],[]);\n");
      }
    }
    StringBuilder fzn = new StringBuilder(decls);
    fzn.append("array [1..")
        .append(out.size())
        .append("] of var int: p:: output_array([1..")
        .append(out.size())
        .append("]) = [")
        .append(String.join(",", out))
        .append("];\n");
    fzn.append(cons).append("solve satisfy;\n");
    return fzn.toString();
  }

  @Test
  void alldifferentKeepsAllSolutions() throws IOException {
    Random random = new Random(2028);
    int posted = 0;
    int satisfiable = 0;
    int trials = Integer.getInteger("gatedAlldifferent.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 4, 2, 2, false);
      posted += run(model, true, "-debug", "-n", "1").contains("% gated alldifferent:") ? 1 : 0;
      Set<String> expected = solutions(run(model, false, "-a", "--lcg", "off"));
      satisfiable += expected.isEmpty() ? 0 : 1;
      assertEquals(
          expected,
          solutions(run(model, true, "-a", "--lcg", "off")),
          "trial " + trial + "\n" + model);
      assertEquals(
          expected, solutions(run(model, true, "-a")), "trial " + trial + " lcg\n" + model);
    }
    assertTrue(posted >= trials / 2, "posted " + posted);
    assertTrue(satisfiable > trials / 4, "satisfiable " + satisfiable);
  }

  /**
   * Items that may be absent must all be present to reach the optimum; the optimum (the sum of the
   * values, minimized while at least some items take a key) stays the same.
   */
  @Test
  void alldifferentKeepsTheOptimum() throws IOException {
    Random random = new Random(31416);
    int posted = 0;
    for (int trial = 0; trial < 10; trial++) {
      String model = withObjective(randomModel(random, 7, 2, 3, false), 7, 5);
      String off = run(model, false, "--lcg", "off");
      String on = run(model, true, "-debug");
      posted += on.contains("% gated alldifferent: 1 constraints") ? 1 : 0;
      assertEquals(objective(off), objective(on), "trial " + trial + "\n" + model);
      assertEquals(objective(off), objective(run(model, true, "--lcg", "off")), "trial " + trial);
    }
    assertTrue(posted >= 5, "posted " + posted);
  }

  // minimize the sum of the values while at least present items have a key
  private static String withObjective(String model, int items, int present) {
    StringBuilder decls = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    List<String> q = new ArrayList<>();
    List<String> d = new ArrayList<>();
    for (int i = 0; i < items; i++) {
      d.add("d" + i);
      if (model.contains("var 0..2: f" + i + ";")) {
        decls.append("var bool: p").append(i).append(";\nvar 0..1: q").append(i).append(";\n");
        cons.append("constraint int_ne_reif(f").append(i).append(",0,p").append(i).append(");\n");
        cons.append("constraint bool2int(p").append(i).append(",q").append(i).append(");\n");
        q.add("q" + i);
      } else {
        present--;
      }
    }
    decls.append("var 0..100: obj:: output_var;\n");
    if (!q.isEmpty()) {
      cons.append("constraint int_lin_le([")
          .append(String.join(",", Collections.nCopies(q.size(), "-1")))
          .append("],[")
          .append(String.join(",", q))
          .append("],")
          .append(-Math.max(0, present))
          .append(");\n");
    }
    cons.append("constraint int_lin_eq([-1,")
        .append(String.join(",", Collections.nCopies(d.size(), "1")))
        .append("],[obj,")
        .append(String.join(",", d))
        .append("],0);\n");
    String body = model.replace("solve satisfy;\n", "");
    int at = body.indexOf("array [1..2] of int");
    return body.substring(0, at) + decls + body.substring(at) + cons + "solve minimize obj;\n";
  }

  private static String objective(String out) {
    assertTrue(out.contains("=========="), "not proved:\n" + out);
    String[] parts = out.split("----------");
    String last = parts[parts.length - 2];
    return Arrays.stream(last.split("\\R"))
        .filter(l -> l.startsWith("obj"))
        .findFirst()
        .orElse(last);
  }

  private String run(String model, boolean on, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    System.setProperty(PROPERTY, Boolean.toString(on));
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
      System.clearProperty(PROPERTY);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }

  private static Set<String> solutions(String out) {
    Set<String> solutions = new TreeSet<>();
    Arrays.stream(out.split("----------"))
        .map(
            s ->
                String.join(
                    " ",
                    Arrays.stream(s.strip().split("\\R"))
                        .filter(l -> !l.isBlank() && !l.startsWith("%"))
                        .toList()))
        .filter(s -> !s.isEmpty() && !s.startsWith("==========") && !s.contains("UNSATISFIABLE"))
        .forEach(solutions::add);
    return solutions;
  }
}
