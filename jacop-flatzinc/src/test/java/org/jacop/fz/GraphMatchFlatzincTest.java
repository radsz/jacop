/*
 * GraphMatchFlatzincTest.java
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
import java.util.Arrays;
import java.util.Random;
import java.util.StringJoiner;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Checks the FlatZinc graph matching and clique constraints of the JaCoP library ({@code
 * jacop_graph_match}, {@code jacop_digraph_match}, {@code jacop_sub_graph_match}, {@code
 * jacop_sub_digraph_match}, {@code jacop_graph_isomorphism}, {@code jacop_clique}), which MiniZinc
 * posts with {@code use_jacop_graph_constraints = true}: on random small graphs with nodes numbered
 * from various first numbers, every solving mode finds as many solutions as a brute force.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
class GraphMatchFlatzincTest {

  private static final int TRIALS = Integer.getInteger("graphmatch.fz.trials", 25);

  private static final String[][] MODES = {{"--lcg", "off"}, {"--lcg"}, {"-f"}};

  @TempDir Path tmp;

  /** A random graph of n nodes numbered from base. */
  private record Graph(int n, int base, int[] from, int[] to, int[] type) {

    static Graph random(Random random, int n, int base, int types) {
      int m = random.nextInt(n * n / 2 + 2);
      int[] from = new int[m];
      int[] to = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = base + random.nextInt(n);
        to[e] = base + random.nextInt(n);
      }
      int[] type = new int[n];
      for (int i = 0; i < n; i++) {
        type[i] = 1 + random.nextInt(types);
      }
      return new Graph(n, base, from, to, type);
    }

    boolean edge(int u, int v, boolean directed) {
      for (int e = 0; e < from.length; e++) {
        if (from[e] - base == u && to[e] - base == v
            || !directed && from[e] - base == v && to[e] - base == u) {
          return true;
        }
      }
      return false;
    }

    String pairs() {
      StringJoiner j = new StringJoiner(",", "[", "]");
      for (int e = 0; e < from.length; e++) {
        j.add(from[e] + "," + to[e]);
      }
      return j.toString();
    }

    String sets() {
      StringJoiner j = new StringJoiner(",", "[", "]");
      for (int u = 0; u < n; u++) {
        StringJoiner s = new StringJoiner(",", "{", "}");
        for (int v = 0; v < n; v++) {
          if (edge(u, v, true)) {
            s.add(Integer.toString(base + v));
          }
        }
        j.add(s.toString());
      }
      return j.toString();
    }

    String types() {
      return Arrays.toString(type).replace(" ", "");
    }
  }

  // injective maps of the source nodes into the target nodes that keep types and relations
  private static int maps(Graph s, Graph t, boolean directed, int[] image, boolean[] used, int i) {
    if (i == s.n()) {
      return 1;
    }
    int count = 0;
    for (int a = 0; a < t.n(); a++) {
      boolean ok = !used[a] && s.type()[i] == t.type()[a];
      for (int j = 0; j < i && ok; j++) {
        ok =
            s.edge(i, j, directed) == t.edge(a, image[j], directed)
                && s.edge(j, i, directed) == t.edge(image[j], a, directed);
      }
      if (ok) {
        used[a] = true;
        image[i] = a;
        count += maps(s, t, directed, image, used, i + 1);
        used[a] = false;
      }
    }
    return count;
  }

  private static int maps(Graph source, Graph target, boolean directed) {
    return maps(source, target, directed, new int[source.n()], new boolean[target.n()], 0);
  }

  private static String model(int n, int lo, int hi, String constraint) {
    return "array [1.."
        + n
        + "] of var "
        + lo
        + ".."
        + hi
        + ": m :: output_array([1.."
        + n
        + "]);\nconstraint "
        + constraint
        + ";\nsolve satisfy;\n";
  }

  private void checkCount(int expected, String model, String what) throws IOException {
    for (String[] mode : MODES) {
      String[] options = Arrays.copyOf(mode, mode.length + 1);
      options[mode.length] = "-a";
      String out = run(model, options);
      assertEquals(
          expected,
          out.split("----------", -1).length - 1,
          what + " " + Arrays.toString(mode) + "\n" + model + "\n" + out);
      assertTrue(
          out.contains(expected == 0 ? "=====UNSATISFIABLE=====" : "=========="),
          what + "\n" + out);
    }
  }

  @Test
  void graphAndDigraphMatchCountTheMapsOfABruteForce() throws IOException {
    Random random = new Random(21);
    for (int trial = 0; trial < TRIALS; trial++) {
      boolean directed = random.nextBoolean();
      int base = random.nextInt(3);
      int n = 1 + random.nextInt(4);
      int m = n + random.nextInt(2);
      int types = 1 + random.nextInt(2);
      Graph target = Graph.random(random, n, base, types);
      Graph pattern = Graph.random(random, m, base, types);
      String c =
          (directed ? "jacop_digraph_match(" : "jacop_graph_match(")
              + target.pairs()
              + ","
              + pattern.pairs()
              + ","
              + target.types()
              + ","
              + pattern.types()
              + ",m,"
              + base
              + ")";
      checkCount(
          maps(target, pattern, directed), model(n, base, base + m - 1, c), "trial " + trial);
    }
  }

  @Test
  void subGraphMatchCountsTheMapsOfABruteForce() throws IOException {
    Random random = new Random(22);
    for (int trial = 0; trial < TRIALS; trial++) {
      boolean directed = random.nextBoolean();
      int patternBase = random.nextInt(3);
      int targetBase = random.nextInt(3);
      int n = 1 + random.nextInt(3);
      int m = n + random.nextInt(3);
      int types = 1 + random.nextInt(2);
      Graph pattern = Graph.random(random, n, patternBase, types);
      Graph target = Graph.random(random, m, targetBase, types);
      String c =
          (directed ? "jacop_sub_digraph_match(" : "jacop_sub_graph_match(")
              + target.pairs()
              + ","
              + pattern.pairs()
              + ","
              + target.types()
              + ","
              + pattern.types()
              + ",m,"
              + patternBase
              + ","
              + targetBase
              + ")";
      checkCount(
          maps(pattern, target, directed),
          model(n, targetBase, targetBase + m - 1, c),
          "trial " + trial);
    }
  }

  @Test
  void graphIsomorphismCountsTheMapsOfABruteForce() throws IOException {
    Random random = new Random(23);
    for (int trial = 0; trial < TRIALS; trial++) {
      int patternBase = random.nextInt(3);
      int targetBase = random.nextInt(3);
      int n = 1 + random.nextInt(4);
      int types = 1 + random.nextInt(2);
      Graph pattern = Graph.random(random, n, patternBase, types);
      Graph target = Graph.random(random, n, targetBase, types);
      String c =
          "jacop_graph_isomorphism("
              + target.sets()
              + ","
              + pattern.sets()
              + ","
              + target.types()
              + ","
              + pattern.types()
              + ",m,"
              + targetBase
              + ","
              + patternBase
              + ")";
      checkCount(
          maps(pattern, target, true),
          model(n, targetBase, targetBase + n - 1, c),
          "trial " + trial);
    }
  }

  @Test
  void cliqueFindsTheLargestClique() throws IOException {
    Random random = new Random(24);
    for (int trial = 0; trial < TRIALS; trial++) {
      int n = 1 + random.nextInt(7);
      int base = random.nextInt(3);
      Graph g = Graph.random(random, n, base, 1);
      int best = 0;
      for (int set = 0; set < 1 << n; set++) {
        boolean ok = true;
        for (int i = 0; i < n && ok; i++) {
          for (int j = i + 1; j < n && ok; j++) {
            ok = (set >> i & 1) == 0 || (set >> j & 1) == 0 || g.edge(i, j, false);
          }
        }
        if (ok) {
          best = Math.max(best, Integer.bitCount(set));
        }
      }
      String model =
          "array [1.."
              + n
              + "] of var bool: c :: output_array([1.."
              + n
              + "]);\nvar 0.."
              + n
              + ": k :: output_var;\nconstraint jacop_clique("
              + g.pairs()
              + ",c,"
              + base
              + ");\nconstraint bool_lin_eq("
              + Arrays.toString(new int[n]).replace("0", "1").replace(" ", "")
              + ",c,k);\nsolve maximize k;\n";
      for (String[] mode : MODES) {
        String out = run(model, mode);
        assertTrue(out.contains("k = " + best + ";"), "trial " + trial + "\n" + model + out);
        assertTrue(out.contains("=========="), "trial " + trial + "\n" + model + out);
      }
    }
  }

  private String run(String model, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }
}
