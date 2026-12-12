/*
 * HybridTable.java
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

package org.jacop.constraints.table;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.ToIntFunction;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.Simplifiable;
import org.jacop.api.Stateful;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.api.Violation;
import org.jacop.constraints.Constraint;
import org.jacop.core.AffineView;
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;

/**
 * HybridTable is a table constraint whose tuples may contain restrictions instead of values: the
 * wildcard {@code *} of short tables, {@code != v}, {@code < v}, {@code <= v}, {@code > v}, {@code
 * >= v}, {@code in S}, {@code not in S}, and comparisons with another column of the same tuple such
 * as {@code x[i] <= x[j] + c}. A tuple of values is allowed if some hybrid tuple accepts it in
 * every column. Such tables are called hybrid tables (Lecoutre et al., IJCAI 2026) or smart tables
 * (Mairy, Deville and Lecoutre, CPAIOR 2015). Ordinary tables, short tables and compressed tables
 * are special cases.
 *
 * <p>Filtering follows CT^bs, "Extending Compact-Table to Basic Smart Tables", Hélène Verhaeghe,
 * Christophe Lecoutre, Yves Deville and Pierre Schaus, CP 2017, which builds on Compact-Table
 * (Demeulenaere et al., CP 2016) and CT* (Verhaeghe, Lecoutre and Schaus, AAAI 2017). The valid
 * hybrid tuples are kept in a reversible sparse bit-set. The values of each column are split into
 * classes, the constants of the column and the intervals between them, so that every unary
 * restriction accepts whole classes; this keeps the bit-sets small even for huge domains. When a
 * variable loses values the bit-set is updated either from the classes that remain (reset) or
 * incrementally from the classes that were removed, with dedicated bit-sets for tuples whose column
 * is {@code = v}, {@code != v}, a lower or an upper bound. Tuples with restrictions between columns
 * are also kept in the bit-set, and in addition are checked one by one, as in tabular reduction, by
 * arc consistency on their restrictions.
 *
 * <p>Large tables often have a key column with thousands of values, each in a few tuples. The
 * supports of such values are kept as lists of their non-zero words rather than full bit-sets, a
 * column of equalities is filtered by one pass over the valid tuples when there are fewer of them
 * than live classes, and the values a filtering removes go in one domain change.
 *
 * <p>The constraint achieves generalized arc consistency when the restrictions between columns of
 * each tuple form a forest, which includes all tables without such restrictions. Otherwise it
 * enforces arc consistency on each tuple and is weaker, but still correct.
 *
 * <p>The table does not listen to every backtrack ({@link #isStateful()} is false): the valid
 * tuples restore themselves from the store's trail at the levels where they changed. So a column
 * queued by {@link #queueVariable(int, Var)} stays in the queue when a failure comes before the
 * table runs and the store backtracks. Each column keeps the level it was queued at and the epoch
 * of that level ({@link Store#levelEpoch(int)}), and consistency() skips a column whose level was
 * removed since: its domain and its live classes are restored together, so it has nothing to lose.
 * Counts of consistency() calls therefore include calls made for such columns alone.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class HybridTable extends Constraint
    implements UsesQueueVariable,
        Stateful,
        SatisfiedPresent,
        Simplifiable,
        Copyable<HybridTable>,
        Explainable,
        PbEncodable,
        Violation {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** Variables within the scope of the constraint. */
  final IntVar[] x;

  /**
   * The restrictions of the hybrid tuples, tuple t in cells[t * arity .. t * arity + arity - 1].
   */
  Restriction[] cells;

  /** The number of hybrid tuples. */
  int tupleCount;

  /** True to expand the tuples with restrictions between columns when the constraint is imposed. */
  private final boolean expandBetweenColumns;

  /**
   * The structures built from the tuples at imposition, shared by the tables over the same tuples
   * (copies, and tables made with {@link #HybridTable(IntVar[], HybridTable)}).
   */
  private final SharedIndex shared;

  private final Map<IntVar, Integer> varMap;

  private final int arity;

  private Store store;

  /** Number of 64-bit words of the bit-sets. */
  private int words;

  // Value classes of each column: constants[i] are the sorted constants mentioned by the unary
  // restrictions of column i. Class 2p + 1 is the constant constants[i][p] and class 2p the
  // interval between constants[i][p - 1] and constants[i][p] (both excluded, unbounded at the
  // ends). Every unary restriction accepts whole classes.
  private int[][] constants;
  private int[][] classMin;
  private int[][] classMax;

  /** The tuples whose restriction on column i accepts class c, null when there are none. */
  private long[][][] supports;

  /** The tuples whose restriction on column i is {@code = v} for the constant of class c. */
  private long[][][] equalSupports;

  /** The tuples whose restriction on column i is {@code != v} for the constant of class c. */
  private long[][][] notEqualSupports;

  // Tuples whose restriction on column i is an upper bound (lower bound, set membership): all of
  // them, and those that accept class c. An upper bound holds iff it accepts the class of the
  // minimum, a lower bound iff it accepts the class of the maximum.
  private long[][] upperAll;
  private long[][][] upperAccept;
  private long[][] lowerAll;
  private long[][][] lowerAccept;
  private long[][] setAll;
  private long[][][] setAccept;

  /** Tuples with a restriction between columns, null when there are none. */
  private long[] binaryAll;

  /** Tuples with a restriction between columns that involves column i. */
  private long[][] binaryColumn;

  /** For each tuple with restrictions between columns, the columns these involve. */
  private int[][] binaryColumns;

  /** For each tuple with restrictions between columns, the columns holding such restrictions. */
  private int[][] binarySources;

  /** The domains of the IN and NOT_IN restrictions, by tuple and column. */
  private IntDomain[][] setDomains;

  private int[][] residues;

  /**
   * The class of the restriction of each tuple on column i, when every restriction of the column is
   * an equality, else null. Columns with many classes and few valid tuples are filtered from it.
   */
  private int[][] tupleClass;

  /** The classes of column i met by a valid tuple are those whose seen[i][c] is seenStamp. */
  private int[][] seen;

  private int seenStamp;

  /** Work space of the classes a filtering removes. */
  private int[] removedClasses;

  /** Work space to order the removed classes, all zero between calls. */
  private long[] classMarks;

  // Supports of the classes without a full bit-set, by column: the non-zero words of class c are
  // sparseWord[i][k] with bits sparseBits[i][k], for k from sparseStart[i][c] to
  // sparseStart[i][c + 1] - 1. The residue of such a class is a position k.
  private int[][] sparseStart;
  private int[][] sparseWord;
  private long[][] sparseBits;

  // The columns filtered from the valid tuples in the current call.
  private boolean[] scanColumn;
  private int[] scanned;

  /** The classes of each column that may still intersect its domain, first liveSize of them. */
  private int[][] live;

  // Reversible sparse bit-set of the valid tuples, as in Compact-Table: the non-zero words are
  // index[0..limit]. Record liveRecord + i of state holds the number of live classes of column i.
  private TrailedTupleSet valid;
  private long[] state;
  private int[] index;
  private long[] mask;

  /** Work space of the tuples whose in or not in restriction accepts a live class. */
  private long[] temp;

  private int liveRecord;

  /** Position of each variable indexed by its store index minus indexOffset, or -1. */
  private int[] positionByIndex;

  private int indexOffset;

  private int[] queue;
  private int queueSize;
  private boolean[] queued;
  private boolean pruning;

  // Under lazy clause generation a column of more than AtomicTrail.HOLE_LIMIT values loses an
  // unsupported class from its middle only by its bounds: keptUnsupported tells that this call left
  // such values, so the constraint stays, and inexact[i] (null until then) that column i may hold
  // them, so it is filtered even when it alone changed.
  private boolean keptUnsupported;
  private boolean[] inexact;

  /** The level at which each column was last queued. */
  private int[] queuedLevel;

  /**
   * The epoch of that level when the column was last queued; it tells a column left by a backtrack.
   */
  private long[] queuedEpoch;

  private InitOnce init = new InitOnce();

  /** The explanations for lazy clause generation, made on first use. */
  private TableExplanation explanation;

  // Work space of the tuples with restrictions between columns.
  private IntDomain[] work;
  private IntDomain[] binarySupport;

  // When the columns involved in restrictions between columns have small spans, the values the
  // tuples with such restrictions support are marked in bit-sets instead of collected in domains:
  // value v of column i is bit v - markBase[i] of marks[i]. markCount[i] counts the marked values
  // and markNeed[i] is the domain size, so a column whose values are all marked is skipped.
  private boolean useMarks;
  private int[] markBase;
  private long[][] marks;
  private int[] markCount;
  private int[] markNeed;
  private static final int MAX_MARK_SPAN = 1 << 16;

  // When moreover these spans are at most 64, a tuple is checked on one word per column: the
  // domain of column k as a bit-set relative to markBase[k] is domainMask[k], and the values the
  // unary restriction of tuple t on column k accepts are unaryMask[t][k].
  private boolean wordMasks;
  private long[] domainMask;
  private long[][] unaryMask;
  private long[] maskWork;

  /**
   * It constructs a hybrid table constraint.
   *
   * @param list the variables in the scope of the constraint.
   * @param tuples the hybrid tuples, each with one restriction per variable.
   */
  public HybridTable(IntVar[] list, Restriction[][] tuples) {
    this(list, tuples, true);
  }

  /**
   * It constructs a hybrid table constraint.
   *
   * @param list the variables in the scope of the constraint.
   * @param tuples the hybrid tuples, each with one restriction per variable.
   * @param expandBetweenColumns true to replace, where it is cheap, a tuple with restrictions
   *     between columns by one tuple per value of the columns they refer to, so that only unary
   *     restrictions remain and the bit-sets handle it.
   * @throws IllegalArgumentException if a variable occurs twice in list, or a variable that is not
   *     fixed has the base of another one (a variable and an affine view of it, or two views of one
   *     variable): the table does not see the changes of its own pruning.
   */
  public HybridTable(IntVar[] list, Restriction[][] tuples, boolean expandBetweenColumns) {

    if (list == null || tuples == null) {
      throw new IllegalArgumentException("HybridTable: list and tuples must not be null");
    }
    checkInputForNullness(new String[] {"list", "tuples"}, list, tuples);
    checkInputForDuplication("list", list);
    checkInputForDuplicationSkipSingletons("list (a view stands for its base)", bases(list));
    this.arity = list.length;
    for (Restriction[] tuple : tuples) {
      if (tuple == null || tuple.length != arity) {
        throw new IllegalArgumentException(
            "HybridTable: each tuple needs one restriction per variable");
      }
      for (int i = 0; i < arity; i++) {
        Restriction r = tuple[i];
        if (r == null) {
          throw new IllegalArgumentException("HybridTable: a restriction is null");
        }
        if (r.isBinary() && (r.column >= arity || r.column == i)) {
          throw new IllegalArgumentException(
              "HybridTable: restriction " + r + " of column " + i + " refers to a wrong column");
        }
      }
    }
    this.x = Arrays.copyOf(list, list.length);
    this.expandBetweenColumns = expandBetweenColumns;
    this.shared = new SharedIndex();
    setTuples(tuples);
    this.varMap = Var.positionMapping(list, false, this.getClass());
    this.queueIndex = 1;
    numberId = idNumber.incrementAndGet();
    setScope(list);
  }

  private static Var[] bases(IntVar[] list) {
    return Arrays.stream(list)
        .map(v -> v instanceof AffineView view ? view.base() : v)
        .toArray(Var[]::new);
  }

  /** A copy over the counterparts of the variables; the restrictions are shared. */
  private HybridTable(HybridTable original, VarMap map) {
    this.arity = original.arity;
    this.x = map.get(original.x);
    this.expandBetweenColumns = original.expandBetweenColumns;
    this.shared = original.shared;
    this.cells = original.cells;
    this.tupleCount = original.tupleCount;
    this.varMap = Var.positionMapping(x, false, this.getClass());
    this.queueIndex = 1;
    numberId = idNumber.incrementAndGet();
    setScope(x);
  }

  /**
   * It constructs a table over other variables with the same tuples as another table. The tuples
   * and the bit-sets built from them are shared, so many tables over one large relation, as in
   * models that post the same table on many pairs of variables, take the memory of one.
   *
   * @param list the variables in the scope of the constraint.
   * @param sameTuples a table with the arity of list whose tuples this table takes.
   * @throws IllegalArgumentException if a variable occurs twice in list, or a variable that is not
   *     fixed has the base of another one.
   */
  public HybridTable(IntVar[] list, HybridTable sameTuples) {
    if (list == null || sameTuples == null) {
      throw new IllegalArgumentException("HybridTable: list and sameTuples must not be null");
    }
    checkInputForNullness("list", list);
    checkInputForDuplication("list", list);
    checkInputForDuplicationSkipSingletons("list (a view stands for its base)", bases(list));
    if (list.length != sameTuples.arity) {
      throw new IllegalArgumentException("HybridTable: list must have the arity of sameTuples");
    }
    this.arity = list.length;
    this.x = Arrays.copyOf(list, list.length);
    this.expandBetweenColumns = sameTuples.expandBetweenColumns;
    this.shared = sameTuples.shared;
    this.cells = sameTuples.shared.original;
    this.tupleCount = sameTuples.shared.originalCount;
    this.varMap = Var.positionMapping(list, false, this.getClass());
    this.queueIndex = 1;
    numberId = idNumber.incrementAndGet();
    setScope(list);
  }

  /**
   * The structures that depend on the tuples only, built by the first of the tables over the same
   * cells that is imposed and taken by the others. The structures that change during search are
   * built by each table.
   */
  private static final class SharedIndex {
    /** The cells as given to the constructor, before any expansion at imposition. */
    Restriction[] original;

    /** The number of tuples of the original cells. */
    int originalCount;

    /** The cells the structures below were built from, null before the first build. */
    Restriction[] cells;

    int[][] constants;
    int[][] classMin;
    int[][] classMax;
    long[][][] supports;
    long[][][] equalSupports;
    long[][][] notEqualSupports;
    long[][] upperAll;
    long[][][] upperAccept;
    long[][] lowerAll;
    long[][][] lowerAccept;
    long[][] setAll;
    long[][][] setAccept;
    long[] binaryAll;
    long[][] binaryColumn;
    int[][] binaryColumns;
    int[][] binarySources;
    IntDomain[][] setDomains;
    int[][] tupleClass;
    int[][] sparseStart;
    int[][] sparseWord;
    long[][] sparseBits;

    /** The key column of the cells it was computed for, see keyColumn(). */
    KeyIndex key;
  }

  private void setTuples(Restriction[][] rows) {
    tupleCount = rows.length;
    cells = new Restriction[tupleCount * arity];
    for (int t = 0; t < tupleCount; t++) {
      System.arraycopy(rows[t], 0, cells, t * arity, arity);
    }
    if (shared.original == null) {
      shared.original = cells;
      shared.originalCount = tupleCount;
    }
  }

  /** Domains up to this size are enumerated to check a restriction; larger ones are kept. */
  private static final int SIMPLIFY_ENUMERATION_LIMIT = 1024;

  /** A tuple is expanded only if the columns it refers to have at most this many combinations. */
  private static final int EXPANSION_LIMIT = 64;

  /**
   * It replaces each tuple with restrictions between columns, whose referred columns have unary
   * restrictions and few values, by one tuple per combination of values of the referred columns. In
   * each of them the referred columns are fixed and the restrictions between columns become
   * comparisons with constants, so the tuples allow the same assignments of the current domains.
   */
  private static Restriction[][] expandBetweenColumns(IntVar[] x, Restriction[][] tuples) {
    List<Restriction[]> result = null;
    for (int t = 0; t < tuples.length; t++) {
      Restriction[][] expanded = expandTuple(x, tuples[t]);
      if (expanded != null && result == null) {
        result = new ArrayList<>(Arrays.asList(tuples).subList(0, t));
      }
      if (result != null) {
        result.addAll(
            expanded == null ? List.<Restriction[]>of(tuples[t]) : Arrays.asList(expanded));
      }
    }
    return result == null ? tuples : result.toArray(new Restriction[0][]);
  }

  /** The expansion of a tuple, or null if it has no restriction between columns or is too large. */
  private static Restriction[][] expandTuple(IntVar[] x, Restriction[] tuple) {
    int arity = tuple.length;
    boolean[] referred = new boolean[arity];
    boolean binary = false;
    for (Restriction r : tuple) {
      if (r.isBinary()) {
        binary = true;
        referred[r.column] = true;
      }
    }
    if (!binary) {
      return null;
    }
    // The values of each referred column that its own restriction accepts.
    int[][] values = new int[arity][];
    long combinations = 1;
    for (int j = 0; j < arity; j++) {
      if (referred[j]) {
        if (tuple[j].isBinary() || x[j].getSize() > EXPANSION_LIMIT) {
          return null;
        }
        List<Integer> accepted = new ArrayList<>();
        for (ValueEnumeration e = x[j].dom().valueEnumeration(); e.hasMoreElements(); ) {
          int v = e.nextElement();
          if (tuple[j].accepts(v)) {
            accepted.add(v);
          }
        }
        values[j] = accepted.stream().mapToInt(Integer::intValue).toArray();
        combinations *= values[j].length;
        if (combinations > EXPANSION_LIMIT) {
          return null;
        }
      }
    }
    List<Restriction[]> rows = new ArrayList<>();
    int[] choice = new int[arity];
    for (long c = 0; c < combinations; c++) {
      long rest = c;
      for (int j = 0; j < arity; j++) {
        if (referred[j]) {
          choice[j] = values[j][(int) (rest % values[j].length)];
          rest /= values[j].length;
        }
      }
      Restriction[] row = new Restriction[arity];
      boolean representable = true;
      for (int i = 0; i < arity && representable; i++) {
        Restriction r = tuple[i];
        if (referred[i]) {
          row[i] = Restriction.eq(choice[i]);
        } else if (r.isBinary()) {
          long bound = (long) choice[r.column] + r.offset;
          representable = bound >= Integer.MIN_VALUE && bound <= Integer.MAX_VALUE;
          row[i] = representable ? Restriction.compare(r.relation, (int) bound) : null;
        } else {
          row[i] = r;
        }
      }
      if (!representable) {
        return null;
      }
      rows.add(row);
    }
    return rows.toArray(new Restriction[0][]);
  }

  /**
   * It constructs a short table constraint, a table in which a special value stands for any value.
   *
   * @param list the variables in the scope of the constraint.
   * @param tuples the tuples.
   * @param star the value which stands for any value.
   */
  public HybridTable(IntVar[] list, int[][] tuples, int star) {
    this(list, toRestrictions(tuples, star));
  }

  /**
   * It constructs a table constraint over tuples of values.
   *
   * @param list the variables in the scope of the constraint.
   * @param tuples the allowed tuples.
   */
  public HybridTable(IntVar[] list, int[][] tuples) {
    this(list, toRestrictions(tuples, null));
  }

  private static Restriction[][] toRestrictions(int[][] tuples, Integer star) {
    if (tuples == null) {
      throw new IllegalArgumentException("HybridTable: tuples is null");
    }
    // One restriction object per distinct value, so a large table costs one reference per entry.
    Map<Integer, Restriction> equal = new HashMap<>();
    Restriction[][] result = new Restriction[tuples.length][];
    for (int t = 0; t < tuples.length; t++) {
      result[t] = new Restriction[tuples[t].length];
      for (int i = 0; i < tuples[t].length; i++) {
        int v = tuples[t][i];
        result[t][i] =
            star != null && v == star
                ? Restriction.any()
                : equal.computeIfAbsent(v, Restriction::eq);
      }
    }
    return result;
  }

  @Override
  public void impose(Store store) {

    this.store = store;
    if (expandBetweenColumns) {
      // an earlier imposition expanded the tuples for the domains it saw, which may be narrower
      // than the domains now; expand the tuples as given again
      cells = shared.original;
      tupleCount = shared.originalCount;
    }
    if (expandBetweenColumns && Arrays.stream(cells).anyMatch(Restriction::isBinary)) {
      // The expansion depends on the domains, so it is done for the domains at imposition.
      Restriction[][] rows = new Restriction[tupleCount][];
      for (int t = 0; t < tupleCount; t++) {
        rows[t] = Arrays.copyOfRange(cells, t * arity, t * arity + arity);
      }
      Restriction[][] expanded = expandBetweenColumns(x, rows);
      if (expanded != rows) {
        setTuples(expanded);
      }
    }
    int n = tupleCount;
    valid = new TrailedTupleSet(n, arity);
    valid.recordOn(store);
    words = valid.words;
    queue = new int[arity];
    queued = new boolean[arity];
    queuedLevel = new int[arity];
    queuedEpoch = new long[arity];
    // an imposition again (LcgSolver.release hands a held table back to the store) starts with an
    // empty queue: the columns queued by the first one were never taken off it
    queueSize = 0;
    // and with a new set of valid tuples, so the first full filtering is due again
    init = new InitOnce();
    buildIndex();

    state = valid.state;
    index = valid.index;
    mask = valid.mask;
    liveRecord = valid.limitRecord + 1;
    temp = new long[words];

    // Initial live classes and removal of the tuples that are not valid.
    live = new int[arity][];
    for (int i = 0; i < arity; i++) {
      int classes = classMin[i].length;
      int[] l = new int[classes];
      int size = 0;
      IntDomain d = x[i].dom();
      for (int c = 0; c < classes; c++) {
        if (classMin[i][c] <= classMax[i][c] && d.isIntersecting(classMin[i][c], classMax[i][c])) {
          l[size++] = c;
        }
      }
      int removed = size;
      for (int c = 0; c < classes; c++) {
        if (classMin[i][c] > classMax[i][c] || !d.isIntersecting(classMin[i][c], classMax[i][c])) {
          l[removed++] = c;
        }
      }
      live[i] = l;
      state[liveRecord + i] = size;
      valid.clearMask();
      for (int p = 0; p < size; p++) {
        addClassToMask(i, l[p]);
      }
      for (int w = 0; w < words; w++) {
        state[w] &= mask[w];
      }
    }
    valid.rebuildIndex();

    work = new IntDomain[arity];
    binarySupport = new IntDomain[arity];
    if (binaryAll != null) {
      useMarks = true;
      markBase = new int[arity];
      marks = new long[arity][];
      markCount = new int[arity];
      markNeed = new int[arity];
      for (int i = 0; i < arity; i++) {
        if (binaryColumn[i] != null) {
          long span = (long) x[i].max() - x[i].min() + 1;
          if (span > MAX_MARK_SPAN) {
            useMarks = false;
          } else {
            markBase[i] = x[i].min();
            marks[i] = new long[(int) ((span + 63) >> 6)];
          }
        }
      }
      wordMasks = useMarks;
      for (int i = 0; i < arity && wordMasks; i++) {
        wordMasks = marks[i] == null || marks[i].length == 1;
      }
      if (wordMasks) {
        domainMask = new long[arity];
        maskWork = new long[arity];
        unaryMask = new long[n][];
        for (int t = 0; t < n; t++) {
          if (binaryColumns[t] == null) {
            continue;
          }
          unaryMask[t] = new long[arity];
          for (int k : binaryColumns[t]) {
            long m = 0L;
            long span = (long) x[k].max() - markBase[k] + 1;
            for (int q = 0; q < span; q++) {
              if (cells[t * arity + k].accepts(markBase[k] + q)) {
                m |= 1L << q;
              }
            }
            unaryMask[t][k] = m;
          }
        }
      }
    }

    positionByIndex = TrailedTupleSet.positionByIndex(x);
    indexOffset = TrailedTupleSet.minIndex(x);

    super.impose(store);
  }

  /** It builds the structures of the tuples, or takes them from a table over the same cells. */
  private void buildIndex() {
    SharedIndex s = shared;
    synchronized (s) {
      if (s.cells != cells) {
        buildClasses();
        buildSupports();
        if (s.cells == null) {
          s.cells = cells;
          s.constants = constants;
          s.classMin = classMin;
          s.classMax = classMax;
          s.supports = supports;
          s.equalSupports = equalSupports;
          s.notEqualSupports = notEqualSupports;
          s.upperAll = upperAll;
          s.upperAccept = upperAccept;
          s.lowerAll = lowerAll;
          s.lowerAccept = lowerAccept;
          s.setAll = setAll;
          s.setAccept = setAccept;
          s.binaryAll = binaryAll;
          s.binaryColumn = binaryColumn;
          s.binaryColumns = binaryColumns;
          s.binarySources = binarySources;
          s.setDomains = setDomains;
          s.tupleClass = tupleClass;
          s.sparseStart = sparseStart;
          s.sparseWord = sparseWord;
          s.sparseBits = sparseBits;
        }
        return;
      }
      constants = s.constants;
      classMin = s.classMin;
      classMax = s.classMax;
      supports = s.supports;
      equalSupports = s.equalSupports;
      notEqualSupports = s.notEqualSupports;
      upperAll = s.upperAll;
      upperAccept = s.upperAccept;
      lowerAll = s.lowerAll;
      lowerAccept = s.lowerAccept;
      setAll = s.setAll;
      setAccept = s.setAccept;
      binaryAll = s.binaryAll;
      binaryColumn = s.binaryColumn;
      binaryColumns = s.binaryColumns;
      binarySources = s.binarySources;
      setDomains = s.setDomains;
      tupleClass = s.tupleClass;
      sparseStart = s.sparseStart;
      sparseWord = s.sparseWord;
      sparseBits = s.sparseBits;
    }
    // The work space of this table.
    residues = new int[arity][];
    seen = new int[arity][];
    int maxClasses = 0;
    for (int i = 0; i < arity; i++) {
      int classes = classMin[i].length;
      residues[i] = new int[classes];
      if (tupleClass[i] != null) {
        seen[i] = new int[classes];
      }
      maxClasses = Math.max(maxClasses, classes);
    }
    removedClasses = new int[maxClasses];
    classMarks = new long[(maxClasses + 63) >> 6];
    scanColumn = new boolean[arity];
    scanned = new int[arity];
  }

  private void buildClasses() {
    constants = new int[arity][];
    classMin = new int[arity][];
    classMax = new int[arity][];
    for (int i = 0; i < arity; i++) {
      List<Integer> values = new ArrayList<>();
      for (int t = 0; t < tupleCount; t++) {
        Restriction r = cells[t * arity + i];
        switch (r.kind) {
          case EQ, NE, LE, GE -> values.add(r.value);
          case IN, NOT_IN -> {
            for (int v : r.values) {
              values.add(v);
            }
          }
          default -> {
            // ANY and COLUMN accept every class.
          }
        }
      }
      int[] cs = values.stream().mapToInt(Integer::intValue).sorted().distinct().toArray();
      constants[i] = cs;
      int classes = 2 * cs.length + 1;
      classMin[i] = new int[classes];
      classMax[i] = new int[classes];
      for (int c = 0; c < classes; c++) {
        int p = c >> 1;
        if ((c & 1) == 1) {
          classMin[i][c] = cs[p];
          classMax[i][c] = cs[p];
        } else {
          // the classes reach the int extremes: a variable may hold values beyond MIN_INT..MAX_INT
          long lo = p == 0 ? Integer.MIN_VALUE : (long) cs[p - 1] + 1;
          long hi = p == cs.length ? Integer.MAX_VALUE : (long) cs[p] - 1;
          if (lo > hi) {
            classMin[i][c] = 1;
            classMax[i][c] = 0;
          } else {
            classMin[i][c] = (int) lo;
            classMax[i][c] = (int) hi;
          }
        }
      }
    }
  }

  private int classOf(int i, int v) {
    int p = Arrays.binarySearch(constants[i], v);
    return p >= 0 ? 2 * p + 1 : -2 * (p + 1);
  }

  private static void setBit(long[][] sets, int c, int t, int words) {
    if (sets[c] == null) {
      sets[c] = new long[words];
    }
    sets[c][t >> 6] |= 1L << t;
  }

  private static long[] setBit(long[] set, int t, int words) {
    long[] s = set == null ? new long[words] : set;
    s[t >> 6] |= 1L << t;
    return s;
  }

  private void buildSupports() {
    int n = tupleCount;
    supports = new long[arity][][];
    equalSupports = new long[arity][][];
    notEqualSupports = new long[arity][][];
    upperAll = new long[arity][];
    upperAccept = new long[arity][][];
    lowerAll = new long[arity][];
    lowerAccept = new long[arity][][];
    setAll = new long[arity][];
    setAccept = new long[arity][][];
    // a table imposed again over other cells builds them again
    binaryAll = null;
    binaryColumn = new long[arity][];
    residues = new int[arity][];
    tupleClass = new int[arity][];
    seen = new int[arity][];
    binaryColumns = new int[n][];
    binarySources = new int[n][];
    setDomains = new IntDomain[n][];

    sparseStart = new int[arity][];
    sparseWord = new int[arity][];
    sparseBits = new long[arity][];

    for (int i = 0; i < arity; i++) {
      int classes = classMin[i].length;
      residues[i] = new int[classes];
      upperAccept[i] = new long[classes][];
      lowerAccept[i] = new long[classes][];
      setAccept[i] = new long[classes][];
      if (onlyEquality(i)) {
        buildEqualitySupports(i);
        continue;
      }
      long[][] sup = new long[classes][];
      long[][] eq = new long[classes][];
      long[][] ne = new long[classes][];
      long[][] upper = new long[classes][];
      long[][] lower = new long[classes][];
      long[][] set = new long[classes][];
      for (int t = 0; t < n; t++) {
        Restriction r = cells[t * arity + i];
        switch (r.kind) {
          case EQ -> {
            int c = classOf(i, r.value);
            setBit(sup, c, t, words);
          }
          case NE -> {
            setBit(ne, classOf(i, r.value), t, words);
            for (int c = 0; c < classes; c++) {
              if (c != classOf(i, r.value)) {
                setBit(sup, c, t, words);
              }
            }
          }
          case LE, GE -> {
            for (int c = 0; c < classes; c++) {
              if (classMin[i][c] <= classMax[i][c] && r.accepts(classMin[i][c])) {
                setBit(sup, c, t, words);
                setBit(r.kind == Restriction.Kind.LE ? upper : lower, c, t, words);
              }
            }
            if (r.kind == Restriction.Kind.LE) {
              upperAll[i] = setBit(upperAll[i], t, words);
            } else {
              lowerAll[i] = setBit(lowerAll[i], t, words);
            }
          }
          case IN, NOT_IN -> {
            for (int c = 0; c < classes; c++) {
              if (classMin[i][c] <= classMax[i][c] && r.accepts(classMin[i][c])) {
                setBit(sup, c, t, words);
                setBit(set, c, t, words);
              }
            }
            setAll[i] = setBit(setAll[i], t, words);
            if (setDomains[t] == null) {
              setDomains[t] = new IntDomain[arity];
            }
            IntDomain d = new IntervalDomain();
            for (int v : r.values) {
              d.unionAdapt(v, v);
            }
            setDomains[t][i] = d;
          }
          default -> {
            // ANY and COLUMN accept every class.
            for (int c = 0; c < classes; c++) {
              setBit(sup, c, t, words);
            }
          }
        }
      }
      for (int t = 0; t < n; t++) {
        Restriction r = cells[t * arity + i];
        if (r.kind == Restriction.Kind.EQ) {
          setBit(eq, classOf(i, r.value), t, words);
        }
      }
      supports[i] = sup;
      equalSupports[i] = eq;
      notEqualSupports[i] = Arrays.stream(ne).allMatch(a -> a == null) ? null : ne;
      upperAccept[i] = upper;
      lowerAccept[i] = lower;
      setAccept[i] = set;
    }
    int maxClasses = 0;
    for (int i = 0; i < arity; i++) {
      maxClasses = Math.max(maxClasses, classMin[i].length);
    }
    removedClasses = new int[maxClasses];
    classMarks = new long[(maxClasses + 63) >> 6];
    scanColumn = new boolean[arity];
    scanned = new int[arity];

    for (int t = 0; t < n; t++) {
      boolean[] involved = new boolean[arity];
      int sources = 0;
      for (int i = 0; i < arity; i++) {
        Restriction r = cells[t * arity + i];
        if (r.isBinary()) {
          involved[i] = true;
          involved[r.column] = true;
          sources++;
        }
      }
      if (sources == 0) {
        continue;
      }
      binaryAll = setBit(binaryAll, t, words);
      int[] cols = new int[arity];
      int count = 0;
      for (int i = 0; i < arity; i++) {
        if (involved[i]) {
          cols[count++] = i;
          binaryColumn[i] = setBit(binaryColumn[i], t, words);
        }
      }
      binaryColumns[t] = Arrays.copyOf(cols, count);
      int[] src = new int[sources];
      int s = 0;
      for (int i = 0; i < arity; i++) {
        if (cells[t * arity + i].isBinary()) {
          src[s++] = i;
        }
      }
      binarySources[t] = src;
    }
  }

  private boolean onlyEquality(int i) {
    for (int t = 0; t < tupleCount; t++) {
      if (cells[t * arity + i].kind != Restriction.Kind.EQ) {
        return false;
      }
    }
    return true;
  }

  /**
   * A class keeps its supports as a list of its non-zero words when at most one word in
   * SPARSE_RATIO is non-zero, as for the many values of a key column of a large table.
   */
  private static final int SPARSE_RATIO = 8;

  /**
   * It builds the supports of a column whose restrictions are all equalities, from the tuples
   * sorted by class, without a full bit-set for the classes with few tuples.
   */
  private void buildEqualitySupports(int i) {
    int n = tupleCount;
    int classes = classMin[i].length;
    int[] tc = new int[n];
    int[] start = new int[classes + 1];
    for (int t = 0; t < n; t++) {
      tc[t] = classOf(i, cells[t * arity + i].value);
      start[tc[t] + 1]++;
    }
    for (int c = 0; c < classes; c++) {
      start[c + 1] += start[c];
    }
    // The tuples by class, in increasing order within a class.
    int[] order = new int[n];
    int[] next = Arrays.copyOf(start, classes);
    for (int t = 0; t < n; t++) {
      order[next[tc[t]]++] = t;
    }
    long[][] sup = new long[classes][];
    int entries = 0;
    for (int c = 0; c < classes; c++) {
      int count = 0;
      int lastWord = -1;
      for (int k = start[c]; k < start[c + 1]; k++) {
        int w = order[k] >> 6;
        if (w != lastWord) {
          count++;
          lastWord = w;
        }
      }
      if (count > 0 && (long) count * SPARSE_RATIO > words) {
        sup[c] = new long[words];
        for (int k = start[c]; k < start[c + 1]; k++) {
          sup[c][order[k] >> 6] |= 1L << order[k];
        }
      } else {
        entries += count;
      }
    }
    if (entries > 0) {
      int[] sStart = new int[classes + 1];
      int[] sWord = new int[entries];
      long[] sBits = new long[entries];
      int e = 0;
      for (int c = 0; c < classes; c++) {
        sStart[c] = e;
        if (sup[c] == null) {
          for (int k = start[c]; k < start[c + 1]; k++) {
            int t = order[k];
            if (e == sStart[c] || sWord[e - 1] != t >> 6) {
              sWord[e++] = t >> 6;
            }
            sBits[e - 1] |= 1L << t;
          }
        }
      }
      sStart[classes] = e;
      sparseStart[i] = sStart;
      sparseWord[i] = sWord;
      sparseBits[i] = sBits;
    }
    supports[i] = sup;
    equalSupports[i] = sup;
    tupleClass[i] = tc;
    seen[i] = new int[classes];
  }

  /** It adds to the mask the tuples whose restriction on column i accepts class c. */
  private void addClassToMask(int i, int c) {
    long[] set = supports[i][c];
    if (set != null) {
      valid.addToMask(set);
      return;
    }
    int[] start = sparseStart[i];
    if (start != null) {
      // Words that are not valid may be set too; the mask is only read on the valid words.
      int[] ws = sparseWord[i];
      long[] bs = sparseBits[i];
      for (int k = start[c]; k < start[c + 1]; k++) {
        mask[ws[k]] |= bs[k];
      }
    }
  }

  /** It adds to the mask the tuples whose restriction on column i is the constant of class c. */
  private void addEqualToMask(int i, int c) {
    if (equalSupports[i] == supports[i]) {
      addClassToMask(i, c);
    } else {
      addToMask(equalSupports[i][c]);
    }
  }

  /**
   * It checks whether a valid tuple, not among the excluded ones, has a restriction on column i
   * that accepts class c.
   */
  private boolean supported(int i, int c, long[] excluded) {
    long[] set = supports[i][c];
    if (set != null) {
      return intersects(i, c, set, excluded);
    }
    int[] start = sparseStart[i];
    if (start == null) {
      return false;
    }
    int from = start[c];
    int to = start[c + 1];
    int[] ws = sparseWord[i];
    long[] bs = sparseBits[i];
    int[] res = residues[i];
    int r = res[c];
    if (r >= from && r < to) {
      long word = state[ws[r]] & bs[r];
      if (excluded != null) {
        word &= ~excluded[ws[r]];
      }
      if (word != 0L) {
        return true;
      }
    }
    // A word that is not valid is zero in state.
    for (int k = from; k < to; k++) {
      long word = state[ws[k]] & bs[k];
      if (excluded != null) {
        word &= ~excluded[ws[k]];
      }
      if (word != 0L) {
        res[c] = k;
        return true;
      }
    }
    return false;
  }

  // ---------------------------------------------------------------------------------------------
  // Trailing.

  @Override
  public void removeLevel(int level) {
    valid.removeLevel(level);
    for (int p = 0; p < queueSize; p++) {
      queued[queue[p]] = false;
    }
    queueSize = 0;
    pruning = false;
  }

  @Override
  public boolean isStateful() {
    // The valid tuples restore themselves from the store's trail, at the levels where they changed.
    // A column left in the queue by a backtrack is skipped by consistency(), see the class comment.
    return false;
  }

  @Override
  public void queueVariable(int level, Var v) {
    if (pruning) {
      return;
    }
    int p = TrailedTupleSet.column(v, x, positionByIndex, indexOffset, varMap);
    if (p >= 0) {
      // the level of the change, which may be below the store's; a column queued again is current
      // even if a backtrack has undone the change that queued it first
      queuedLevel[p] = level;
      queuedEpoch[p] = store.levelEpoch(level);
      if (!queued[p]) {
        queued[p] = true;
        queue[queueSize++] = p;
      }
    }
  }

  // ---------------------------------------------------------------------------------------------
  // Reversible sparse bit-set.

  private int limit() {
    return valid.limit();
  }

  private void addToMask(long[] set) {
    if (set != null) {
      valid.addToMask(set);
    }
  }

  /** It adds to the mask the tuples of all that are not in accepted. */
  private void addToMaskDifference(long[] all, long[] accepted) {
    int limit = limit();
    if (accepted == null) {
      addToMask(all);
      return;
    }
    for (int p = 0; p <= limit; p++) {
      int w = index[p];
      mask[w] |= all[w] & ~accepted[w];
    }
  }

  /** It checks whether the valid tuples, without the excluded ones, meet the set. */
  private boolean intersects(int i, int c, long[] set, long[] excluded) {
    int[] res = residues[i];
    int r = res[c];
    if (excluded == null) {
      if ((state[r] & set[r]) != 0L) {
        return true;
      }
    } else if ((state[r] & set[r] & ~excluded[r]) != 0L) {
      return true;
    }
    int limit = limit();
    for (int p = 0; p <= limit; p++) {
      int w = index[p];
      long word = state[w] & set[w];
      if (excluded != null) {
        word &= ~excluded[w];
      }
      if (word != 0L) {
        res[c] = w;
        return true;
      }
    }
    return false;
  }

  private boolean intersects(long[] set) {
    int limit = limit();
    for (int p = 0; p <= limit; p++) {
      int w = index[p];
      if ((state[w] & set[w]) != 0L) {
        return true;
      }
    }
    return false;
  }

  // ---------------------------------------------------------------------------------------------
  // Propagation.

  @Override
  public void consistency(Store store) {

    valid.newEpochIfNeeded(store.level);
    pruning = false;
    valid.changed = false;
    keptUnsupported = false;

    if (limit() < 0) {
      throw Store.failException;
    }

    // The queue stays consistent when an update fails, since no backtrack empties it. A column
    // left in it by a backtrack has no live class to lose and is skipped, so only the columns that
    // lost one count.
    int changed = 0;
    int onlyChanged = -1;
    while (queueSize > 0) {
      int i = queue[--queueSize];
      queued[i] = false;
      // the change that queued it was undone by a backtrack before this call
      if (queuedEpoch[i] != store.levelEpoch(queuedLevel[i])) {
        continue;
      }
      if (updateTable(i)) {
        changed++;
        onlyChanged = changed == 1 ? i : -1;
      }
    }

    // Restrictions between columns can remove further values of the changed column itself, for
    // example x[1] > x[2] and x[2] >= x[1] - 1 in one tuple, and the tuples they remove may have
    // been the only supports of other values of that column. The tuples that involve the column
    // are looked at before the revision, which removes some of them.
    if (onlyChanged >= 0
        && binaryColumn[onlyChanged] != null
        && intersects(binaryColumn[onlyChanged])) {
      onlyChanged = -1;
    }

    // The changed column may hold values of classes no tuple supports, kept by an earlier call.
    if (onlyChanged >= 0 && inexact != null && inexact[onlyChanged]) {
      onlyChanged = -1;
    }

    // A tuple the revision removes may have been the only support of a value of the changed
    // column too, for example x[0] = -1 supported only by a tuple with x[1] <= x[2].
    if (binaryAll != null && reviseBinaryTuples()) {
      onlyChanged = -1;
    }

    if (init.begin(store)) {
      onlyChanged = -1;
      changed = arity;
    } else if (!valid.changed && (binaryAll == null || !intersects(binaryAll))) {
      // The valid tuples are those of the previous call, which supported every remaining value.
      return;
    }

    pruning = true;
    int notGround = 0;
    try {
      boolean anyScanned = scanValidTuples(onlyChanged);
      for (int i = 0; i < arity; i++) {
        IntVar xi = x[i];
        boolean wasSingleton = xi.singleton();
        if (i != onlyChanged && (!wasSingleton || changed > 0) && !supportedByRestrictions(i)) {
          filterDomain(i, anyScanned && scanColumn[i]);
        }
        if (!xi.singleton()) {
          notGround++;
        }
      }
    } finally {
      // No backtrack resets it, and a failure here must not hide the next changes.
      pruning = false;
    }

    // a column that kept values no tuple supports needs the constraint until it loses them
    if (notGround <= 1 && !keptUnsupported) {
      removeConstraint();
    }
  }

  private int liveSize(int i) {
    return (int) state[liveRecord + i];
  }

  private void setLiveSize(int i, int size) {
    valid.set(liveRecord + i, size);
  }

  /**
   * It updates the valid tuples after the domain of variable i changed.
   *
   * @return true when the column lost a live class.
   */
  private boolean updateTable(int i) {

    IntDomain d = x[i].dom();
    int[] l = live[i];
    int size = liveSize(i);
    int[] cMin = classMin[i];
    int[] cMax = classMax[i];
    int s = size;
    int p = 0;
    while (p < s) {
      int c = l[p];
      int lo = cMin[c];
      int hi = cMax[c];
      if (lo == hi ? d.contains(lo) : d.isIntersecting(lo, hi)) {
        p++;
      } else {
        s--;
        l[p] = l[s];
        l[s] = c;
      }
    }
    if (s == size) {
      return false;
    }
    setLiveSize(i, s);

    valid.clearMask();
    if (s <= size - s) {
      for (int k = 0; k < s; k++) {
        addClassToMask(i, l[k]);
      }
    } else {
      for (int k = s; k < size; k++) {
        addEqualToMask(i, l[k]);
      }
      if (notEqualSupports[i] != null && d.singleton()) {
        addToMask(notEqualSupports[i][classOf(i, d.value())]);
      }
      if (upperAll[i] != null) {
        addToMaskDifference(upperAll[i], upperAccept[i][classOf(i, d.min())]);
      }
      if (lowerAll[i] != null) {
        addToMaskDifference(lowerAll[i], lowerAccept[i][classOf(i, d.max())]);
      }
      if (setAll[i] != null) {
        addToMaskDifference(setAll[i], acceptedBySet(i, l, s));
      }
      valid.reverseMask();
    }
    valid.intersectWithMask();

    if (limit() < 0) {
      throw Store.failException;
    }
    return true;
  }

  /** The tuples whose in or not in restriction on column i accepts one of the live classes. */
  private long[] acceptedBySet(int i, int[] l, int s) {
    int limit = limit();
    for (int p = 0; p <= limit; p++) {
      temp[index[p]] = 0L;
    }
    for (int k = 0; k < s; k++) {
      long[] accepted = setAccept[i][l[k]];
      if (accepted != null) {
        for (int p = 0; p <= limit; p++) {
          int w = index[p];
          temp[w] |= accepted[w];
        }
      }
    }
    return temp;
  }

  /**
   * It checks every valid tuple with restrictions between columns by arc consistency on its
   * restrictions, removes the tuples that fail and collects the values the others support.
   *
   * @return true if a tuple was removed.
   */
  private boolean reviseBinaryTuples() {

    if (useMarks) {
      for (int i = 0; i < arity; i++) {
        if (marks[i] != null) {
          resetMarks(i);
        }
      }
    } else {
      Arrays.fill(binarySupport, null);
    }
    boolean removed = false;
    int limit = limit();
    for (int p = limit; p >= 0; p--) {
      int w = index[p];
      long bits = state[w] & binaryAll[w];
      while (bits != 0L) {
        int b = Long.numberOfTrailingZeros(bits);
        bits &= bits - 1;
        int t = (w << 6) + b;
        boolean consistent;
        if (wordMasks) {
          consistent = reviseTupleOnWords(t);
        } else if (useMarks && binarySources[t].length == 1) {
          consistent = reviseSingleRestriction(t);
        } else {
          consistent = reviseTuple(t);
        }
        if (!consistent) {
          valid.removeTuple(t, p);
          removed = true;
        }
      }
    }
    if (limit() < 0) {
      throw Store.failException;
    }
    return removed;
  }

  private void resetMarks(int i) {
    if (wordMasks) {
      marks[i][0] = 0L;
      domainMask[i] = wordOf(i, x[i].dom());
    } else {
      Arrays.fill(marks[i], 0L);
    }
    markCount[i] = 0;
    markNeed[i] = x[i].getSize();
  }

  /** The values of d as a bit-set relative to markBase[i]. */
  private long wordOf(int i, IntDomain d) {
    return d.bitsFrom(markBase[i]);
  }

  /** The bit-set of the positions p with p at most bound, for 64 positions. */
  private static long atMostWord(long bound) {
    if (bound < 0) {
      return 0L;
    }
    return bound >= 63 ? -1L : (1L << (bound + 1)) - 1;
  }

  /** The bit-set of the positions p with p at least bound, for 64 positions. */
  private static long atLeastWord(long bound) {
    if (bound > 63) {
      return 0L;
    }
    return bound <= 0 ? -1L : -1L << bound;
  }

  private static long shiftWord(long m, long by) {
    if (by >= 64 || by <= -64) {
      return 0L;
    }
    return by >= 0 ? m << by : m >>> -by;
  }

  /**
   * It removes from mi the positions p without a position q in mj such that p relation q + offset.
   */
  private static long reviseWord(long mi, Restriction.Relation relation, long mj, long offset) {
    return switch (relation) {
      case LT -> mi & atMostWord(63 - Long.numberOfLeadingZeros(mj) + offset - 1);
      case LE -> mi & atMostWord(63 - Long.numberOfLeadingZeros(mj) + offset);
      case GT -> mi & atLeastWord(Long.numberOfTrailingZeros(mj) + offset + 1);
      case GE -> mi & atLeastWord(Long.numberOfTrailingZeros(mj) + offset);
      case EQ -> mi & shiftWord(mj, offset);
      case NE -> Long.bitCount(mj) == 1 ? mi & ~shiftWord(mj, offset) : mi;
    };
  }

  /** It checks a tuple by arc consistency on one word per column and marks what it supports. */
  private boolean reviseTupleOnWords(int t) {
    int base = t * arity;
    int[] cols = binaryColumns[t];
    long[] unary = unaryMask[t];
    long[] m = maskWork;
    for (int k : cols) {
      long d = domainMask[k] & unary[k];
      if (d == 0L) {
        return false;
      }
      m[k] = d;
    }
    int[] sources = binarySources[t];
    boolean changed = true;
    while (changed) {
      changed = false;
      for (int i : sources) {
        Restriction r = cells[base + i];
        int j = r.column;
        // x[i] relation x[j] + offset in positions: p relation q + markBase[j] + offset -
        // markBase[i]
        long shift = (long) markBase[j] + r.offset - markBase[i];
        long mi = reviseWord(m[i], r.relation, m[j], shift);
        if (mi == 0L) {
          return false;
        }
        long mj = reviseWord(m[j], converse(r.relation), mi, -shift);
        if (mj == 0L) {
          return false;
        }
        if (mi != m[i] || mj != m[j]) {
          m[i] = mi;
          m[j] = mj;
          changed = true;
        }
      }
    }
    for (int k : cols) {
      long[] mk = marks[k];
      long before = mk[0];
      long after = before | m[k];
      if (after != before) {
        mk[0] = after;
        markCount[k] = Long.bitCount(after);
      }
    }
    return true;
  }

  private boolean marked(int i, int v) {
    int k = v - markBase[i];
    return (marks[i][k >> 6] & 1L << k) != 0L;
  }

  private void mark(int i, int v) {
    int k = v - markBase[i];
    long bit = 1L << k;
    long[] m = marks[i];
    if ((m[k >> 6] & bit) == 0L) {
      m[k >> 6] |= bit;
      markCount[i]++;
    }
  }

  private boolean fullyMarked(int i) {
    return markCount[i] >= markNeed[i];
  }

  /** It tells whether the tuples with restrictions between columns support every value of x[i]. */
  private boolean supportedByRestrictions(int i) {
    return useMarks && binaryColumn[i] != null && fullyMarked(i);
  }

  /**
   * It marks the values of d between min and max that r accepts; it tells whether there are any.
   */
  private boolean markRange(int i, IntDomain d, Restriction r, long min, long max) {
    long from = Math.max(min, d.min());
    long to = Math.min(max, d.max());
    if (from > to) {
      return false;
    }
    boolean found = false;
    int v = d.contains((int) from) ? (int) from : d.nextValue((int) from);
    while (v <= to) {
      if (r.accepts(v)) {
        found = true;
        mark(i, v);
        if (fullyMarked(i)) {
          return true;
        }
      }
      int next = d.nextValue(v);
      if (next == v) {
        break;
      }
      v = next;
    }
    return found;
  }

  /** The smallest value of d that r accepts, or Long.MAX_VALUE if there is none. */
  private static long firstAccepted(IntDomain d, Restriction r) {
    int v = d.min();
    while (true) {
      if (r.accepts(v)) {
        return v;
      }
      int next = d.nextValue(v);
      if (next == v) {
        return Long.MAX_VALUE;
      }
      v = next;
    }
  }

  /** The largest value of d that r accepts, or Long.MIN_VALUE if there is none. */
  private static long lastAccepted(IntDomain d, Restriction r) {
    int v = d.max();
    while (true) {
      if (r.accepts(v)) {
        return v;
      }
      int previous = d.previousValue(v);
      if (previous == v) {
        return Long.MIN_VALUE;
      }
      v = previous;
    }
  }

  /**
   * It checks a tuple with a single restriction between columns, x[i] relation x[j] + offset, and
   * marks the values it supports in both columns, without building domains.
   */
  private boolean reviseSingleRestriction(int t) {
    int base = t * arity;
    int i = binarySources[t][0];
    Restriction r = cells[base + i];
    int j = r.column;
    Restriction rj = cells[base + j];
    Restriction any = Restriction.any();
    IntDomain di = x[i].dom();
    IntDomain dj = x[j].dom();
    long c = r.offset;
    long minJ = firstAccepted(dj, rj);
    if (minJ == Long.MAX_VALUE) {
      return false;
    }
    long maxJ = lastAccepted(dj, rj);
    long minI = di.min();
    long maxI = di.max();
    switch (r.relation) {
      case LT, LE -> {
        long strict = r.relation == Restriction.Relation.LT ? 1 : 0;
        // x[i] <= x[j] + c - strict
        if (minI > maxJ + c - strict) {
          return false;
        }
        if (!fullyMarked(i)) {
          markRange(i, di, any, Long.MIN_VALUE, maxJ + c - strict);
        }
        if (!fullyMarked(j)) {
          markRange(j, dj, rj, minI - c + strict, Long.MAX_VALUE);
        }
      }
      case GT, GE -> {
        long strict = r.relation == Restriction.Relation.GT ? 1 : 0;
        // x[i] >= x[j] + c + strict
        if (maxI < minJ + c + strict) {
          return false;
        }
        if (!fullyMarked(i)) {
          markRange(i, di, any, minJ + c + strict, Long.MAX_VALUE);
        }
        if (!fullyMarked(j)) {
          markRange(j, dj, rj, Long.MIN_VALUE, maxI - c - strict);
        }
      }
      case EQ -> {
        boolean found = false;
        long from = Math.max(minI, minJ + c);
        long to = Math.min(maxI, maxJ + c);
        if (from > to) {
          return false;
        }
        int v = di.contains((int) from) ? (int) from : di.nextValue((int) from);
        while (v <= to) {
          long w = v - c;
          if (dj.contains((int) w) && rj.accepts((int) w)) {
            if (!found) {
              found = true;
            }
            mark(i, v);
            mark(j, (int) w);
            if (fullyMarked(i) && fullyMarked(j)) {
              break;
            }
          }
          int next = di.nextValue(v);
          if (next == v) {
            break;
          }
          v = next;
        }
        return found;
      }
      case NE -> {
        boolean singleI = minI == maxI;
        boolean singleJ = minJ == maxJ;
        if (singleI && singleJ && minI == minJ + c) {
          return false;
        }
        if (!fullyMarked(i)) {
          if (singleJ) {
            markRange(
                i,
                di,
                Restriction.ne(Math.clamp(minJ + c, Integer.MIN_VALUE, Integer.MAX_VALUE)),
                Long.MIN_VALUE,
                Long.MAX_VALUE);
          } else {
            markRange(i, di, any, Long.MIN_VALUE, Long.MAX_VALUE);
          }
        }
        if (!fullyMarked(j)) {
          if (singleI) {
            long forbidden = minI - c;
            int v = dj.min();
            while (true) {
              if (v != forbidden && rj.accepts(v)) {
                mark(j, v);
              }
              int next = dj.nextValue(v);
              if (next == v) {
                break;
              }
              v = next;
            }
          } else {
            markRange(j, dj, rj, Long.MIN_VALUE, Long.MAX_VALUE);
          }
        }
      }
    }
    return true;
  }

  private boolean reviseTuple(int t) {
    int base = t * arity;
    int[] cols = binaryColumns[t];
    for (int i : cols) {
      IntDomain d = unary(t, i, cells[base + i], x[i].dom());
      if (d.isEmpty()) {
        return false;
      }
      work[i] = d;
    }
    int[] sources = binarySources[t];
    boolean changed = true;
    while (changed) {
      changed = false;
      for (int i : sources) {
        Restriction r = cells[base + i];
        int j = r.column;
        IntDomain di = work[i];
        IntDomain dj = work[j];
        IntDomain ni = revise(di, r.relation, dj, r.offset);
        if (ni.isEmpty()) {
          return false;
        }
        IntDomain nj = revise(dj, converse(r.relation), ni, -(long) r.offset);
        if (nj.isEmpty()) {
          return false;
        }
        if (ni != di) {
          work[i] = ni;
          changed = true;
        }
        if (nj != dj) {
          work[j] = nj;
          changed = true;
        }
      }
    }
    for (int i : cols) {
      if (useMarks) {
        if (!fullyMarked(i)) {
          markRange(i, work[i], Restriction.any(), Long.MIN_VALUE, Long.MAX_VALUE);
        }
      } else {
        binarySupport[i] = binarySupport[i] == null ? work[i] : binarySupport[i].union(work[i]);
      }
    }
    return true;
  }

  private IntDomain unary(int t, int i, Restriction r, IntDomain d) {
    return switch (r.kind) {
      case ANY, COLUMN -> d;
      case EQ -> d.contains(r.value) ? new IntervalDomain(r.value, r.value) : new IntervalDomain();
      case NE -> d.contains(r.value) ? d.subtract(r.value) : d;
      case LE -> atMost(d, r.value);
      case GE -> atLeast(d, r.value);
      case IN -> d.intersect(setDomains[t][i]);
      case NOT_IN -> d.subtract(setDomains[t][i]);
    };
  }

  private static Restriction.Relation converse(Restriction.Relation relation) {
    return switch (relation) {
      case LT -> Restriction.Relation.GT;
      case LE -> Restriction.Relation.GE;
      case EQ -> Restriction.Relation.EQ;
      case NE -> Restriction.Relation.NE;
      case GE -> Restriction.Relation.LE;
      case GT -> Restriction.Relation.LT;
    };
  }

  /** It removes from d the values v without a value w of e such that v relation w + offset. */
  private static IntDomain revise(
      IntDomain d, Restriction.Relation relation, IntDomain e, long offset) {
    return switch (relation) {
      case LT -> atMost(d, e.max() + offset - 1);
      case LE -> atMost(d, e.max() + offset);
      case GT -> atLeast(d, e.min() + offset + 1);
      case GE -> atLeast(d, e.min() + offset);
      case EQ -> {
        IntDomain shifted = shift(e, offset);
        yield shifted.contains(d) ? d : d.intersect(shifted);
      }
      case NE -> {
        if (e.singleton()) {
          long v = e.value() + offset;
          yield v >= d.min() && v <= d.max() && d.contains((int) v) ? d.subtract((int) v) : d;
        }
        yield d;
      }
    };
  }

  private static IntDomain atMost(IntDomain d, long max) {
    if (max >= d.max()) {
      return d;
    }
    if (max < d.min()) {
      return new IntervalDomain();
    }
    return d.intersect(d.min(), (int) max);
  }

  private static IntDomain atLeast(IntDomain d, long min) {
    if (min <= d.min()) {
      return d;
    }
    if (min > d.max()) {
      return new IntervalDomain();
    }
    return d.intersect((int) min, d.max());
  }

  private static IntDomain shift(IntDomain d, long offset) {
    if (offset == 0) {
      return d;
    }
    IntervalDomain result = new IntervalDomain(d.noIntervals() + 1);
    for (IntervalEnumeration e = d.intervalEnumeration(); e.hasMoreElements(); ) {
      Interval in = e.nextElement();
      long lo = Math.max(in.min() + offset, Integer.MIN_VALUE);
      long hi = Math.min(in.max() + offset, Integer.MAX_VALUE);
      if (lo <= hi) {
        result.unionAdapt((int) lo, (int) hi);
      }
    }
    return result;
  }

  /**
   * A column whose restrictions are all equalities is filtered from the valid tuples, rather than
   * by looking for a support of each live class, when it has more than SCAN_RATIO live classes per
   * valid tuple.
   */
  private static final int SCAN_RATIO = 1;

  /**
   * It marks, for the columns that are cheaper to filter from the valid tuples, the classes these
   * tuples meet; it tells whether there are such columns, which scanColumn then gives.
   */
  private boolean scanValidTuples(int onlyChanged) {
    int limit = limit();
    int count = 0;
    boolean any = false;
    for (int i = 0; i < arity; i++) {
      scanColumn[i] = false;
      if (i == onlyChanged || tupleClass[i] == null || binaryColumn[i] != null) {
        continue;
      }
      if (!any) {
        for (int p = 0; p <= limit; p++) {
          count += Long.bitCount(state[index[p]]);
        }
        any = true;
      }
      scanColumn[i] = !x[i].singleton() && (long) count * SCAN_RATIO < liveSize(i);
    }
    int columns = 0;
    for (int i = 0; i < arity; i++) {
      if (scanColumn[i]) {
        scanned[columns++] = i;
      }
    }
    if (columns == 0) {
      return false;
    }
    if (seenStamp == Integer.MAX_VALUE) {
      for (int[] stamps : seen) {
        if (stamps != null) {
          Arrays.fill(stamps, 0);
        }
      }
      seenStamp = 0;
    }
    int stamp = ++seenStamp;
    for (int p = 0; p <= limit; p++) {
      int w = index[p];
      long bits = state[w];
      while (bits != 0L) {
        int t = (w << 6) + Long.numberOfTrailingZeros(bits);
        bits &= bits - 1;
        for (int k = 0; k < columns; k++) {
          int i = scanned[k];
          int c = tupleClass[i][t];
          seen[i][c] = stamp;
        }
      }
    }
    return true;
  }

  /**
   * It removes the values of variable i that no valid tuple supports.
   *
   * @param i the column.
   * @param fromScan true when the classes the valid tuples meet are marked in seen[i].
   */
  private void filterDomain(int i, boolean fromScan) {

    IntVar xi = x[i];
    int[] l = live[i];
    int size = liveSize(i);
    int[] cMin = classMin[i];
    int[] cMax = classMax[i];
    int[] stamps = seen[i];
    long[] excluded = binaryColumn[i];
    IntDomain extra = null;
    if (excluded != null) {
      if (!intersects(excluded)) {
        excluded = null;
      } else if (!useMarks) {
        extra = binarySupport[i] == null ? new IntervalDomain() : binarySupport[i];
      }
    }
    // Without restrictions between columns whole classes go, and they are removed at the end.
    int removed = 0;
    IntDomain d = xi.dom();
    int s = size;
    int p = 0;
    // a domain of many intervals answers contains by a binary search, and the live classes come
    // in no order: on many classes its values are copied to a bit set first (CrosswordDesign,
    // XCSP 2026: word columns of 130,000 values with thousands of holes, checked at every node)
    long[] mask =
        s >= MASK_CLASSES
                && d.noIntervals() >= MASK_INTERVALS
                && (long) d.max() - d.min() < MASK_RANGE
            ? domainMask(d)
            : null;
    int maskBase = mask == null ? 0 : d.min();
    int maskMax = mask == null ? 0 : d.max();
    while (p < s) {
      int c = l[p];
      int lo = cMin[c];
      int hi = cMax[c];
      boolean alive;
      if (lo == hi && mask != null) {
        int b = lo - maskBase;
        alive = lo >= maskBase && lo <= maskMax && (mask[b >>> 6] & (1L << b)) != 0;
      } else {
        alive = lo == hi ? d.contains(lo) : d.isIntersecting(lo, hi);
      }
      if (alive && (fromScan ? stamps[c] != seenStamp : !supported(i, c, excluded))) {
        if (excluded == null) {
          removedClasses[removed++] = c;
          alive = false;
        } else if (useMarks) {
          removeUnmarked(i, xi, lo, hi);
          d = xi.dom();
          alive = d.isIntersecting(lo, hi);
        } else {
          IntDomain unsupported = d.intersect(lo, hi).subtract(extra);
          for (int k = 0; k < unsupported.noIntervals(); k++) {
            if (removeClass(xi, unsupported.leftElement(k), unsupported.rightElement(k))) {
              keepUnsupported(i);
            }
          }
          d = xi.dom();
          alive = d.isIntersecting(lo, hi);
        }
      }
      if (alive) {
        p++;
      } else {
        s--;
        l[p] = l[s];
        l[s] = c;
      }
    }
    if (removed > 0 && removeClasses(i, removed)) {
      // the classes whose values were kept stay live, to be removed when they can be
      d = xi.dom();
      for (int k = s; k < size; k++) {
        int c = l[k];
        if (d.isIntersecting(cMin[c], cMax[c])) {
          l[k] = l[s];
          l[s++] = c;
        }
      }
      keepUnsupported(i);
    }
    if (s != size) {
      setLiveSize(i, s);
    }
  }

  private void keepUnsupported(int i) {
    keptUnsupported = true;
    if (inexact == null) {
      inexact = new boolean[arity];
    }
    inexact[i] = true;
  }

  /** The fewest live classes and intervals of a domain for which filterDomain copies it to bits. */
  private static final int MASK_CLASSES = 512;

  private static final int MASK_INTERVALS = 16;

  private static final long MASK_RANGE = 1L << 22;

  // the bits of the values of a domain, from its least value, in a reused array
  private long[] maskBits = new long[0];

  private long[] domainMask(IntDomain d) {
    int base = d.min();
    int words = (int) (((long) d.max() - base) >>> 6) + 1;
    if (maskBits.length < words) {
      maskBits = new long[words];
    } else {
      Arrays.fill(maskBits, 0, words, 0L);
    }
    long[] bits = maskBits;
    for (int k = 0; k < d.noIntervals(); k++) {
      int from = d.leftElement(k) - base;
      int to = d.rightElement(k) - base;
      int fw = from >>> 6;
      int tw = to >>> 6;
      if (fw == tw) {
        bits[fw] |= (-1L << from) & (-1L >>> (63 - (to & 63)));
      } else {
        bits[fw] |= -1L << from;
        for (int w = fw + 1; w < tw; w++) {
          bits[w] = -1L;
        }
        bits[tw] |= -1L >>> (63 - (to & 63));
      }
    }
    return bits;
  }

  /** Below this many classes, the classes a filtering removes are removed one by one. */
  private static final int BATCH_REMOVAL = 4;

  /**
   * It removes from x[i] the values of the classes removedClasses[0..count - 1].
   *
   * @return true when x[i] kept some of them, see {@link #removeClass}.
   */
  private boolean removeClasses(int i, int count) {
    IntVar xi = x[i];
    if (count < BATCH_REMOVAL) {
      boolean kept = false;
      for (int k = 0; k < count; k++) {
        int c = removedClasses[k];
        kept |= removeClass(xi, classMin[i][c], classMax[i][c]);
      }
      return kept;
    }
    // One domain change instead of one per class. The classes are ordered as their values, so
    // they are put in order through a bit-set.
    int first = Integer.MAX_VALUE;
    int last = 0;
    for (int k = 0; k < count; k++) {
      int c = removedClasses[k];
      classMarks[c >> 6] |= 1L << c;
      first = Math.min(first, c >> 6);
      last = Math.max(last, c >> 6);
    }
    IntervalDomain unsupported = new IntervalDomain(count + 1);
    int[] cMin = classMin[i];
    int[] cMax = classMax[i];
    for (int w = first; w <= last; w++) {
      long bits = classMarks[w];
      classMarks[w] = 0L;
      while (bits != 0L) {
        int c = (w << 6) + Long.numberOfTrailingZeros(bits);
        bits &= bits - 1;
        unsupported.unionAdapt(cMin[c], cMax[c]);
      }
    }
    if (store.domainChangeRecorder == null) {
      xi.domain.inComplement(store.level, xi, unsupported);
      return false;
    }
    // under lazy clause generation a large x[i] loses only the classes at its ends: every value
    // removed from its middle would be an atom
    AtomicTrail.inComplement(store, xi, unsupported);
    return xi.domain.isIntersecting(unsupported);
  }

  /** It removes the values of x[i] between min and max that no tuple marked as supported. */
  private void removeUnmarked(int i, IntVar xi, int min, int max) {
    if (fullyMarked(i)) {
      return;
    }
    IntDomain d = xi.dom();
    int v = Math.max(min, d.min());
    if (!d.contains(v)) {
      v = d.nextValue(v);
    }
    while (v <= max && d.contains(v)) {
      int next = d.nextValue(v);
      if (!marked(i, v)) {
        xi.domain.inComplement(store.level, xi, v);
        d = xi.dom();
      }
      if (next == v) {
        break;
      }
      v = next;
    }
  }

  /**
   * It removes the values of x[i] between min and max.
   *
   * @return true when x[i] kept some of them: under lazy clause generation a wide interval goes
   *     from the middle of a large x[i] only as bounds ({@link AtomicTrail#inComplement}).
   */
  private boolean removeClass(IntVar xi, int min, int max) {
    if (min == max) {
      xi.domain.inComplement(store.level, xi, min);
    } else if (store.domainChangeRecorder == null) {
      xi.domain.inComplement(store.level, xi, min, max);
    } else {
      AtomicTrail.inComplement(store, xi, new IntervalDomain(min, max));
      return xi.domain.isIntersecting(min, max);
    }
    return false;
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  @Override
  public boolean satisfied() {
    if (!grounded()) {
      return false;
    }
    int[] values = new int[arity];
    for (int i = 0; i < arity; i++) {
      values[i] = x[i].value();
    }
    for (int t = 0; t < tupleCount; t++) {
      if (accepts(cells, t * arity, arity, values)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Returns the clause rows of a table over 0/1 variables ({@link TableClauses}): its prime
   * implicates over the columns not fixed, for the linear relaxation. They hold within the current
   * domains, so they are made at the root.
   *
   * @return the rows, empty when a column not fixed is not 0/1 or the table is too large
   */
  public List<LinearForm> clauseRows() {
    if (getClass() != HybridTable.class) {
      return List.of();
    }
    return TableClauses.of(
        x,
        tupleCount,
        values -> {
          for (int t = 0; t < tupleCount; t++) {
            if (accepts(cells, t * arity, arity, values)) {
              return true;
            }
          }
          return false;
        });
  }

  /**
   * The violation for local search: 0 when some hybrid tuple accepts the values, otherwise the
   * fewest columns that any hybrid tuple rejects, the Hamming distance from the values to the
   * table. A move that brings the values closer to a tuple lowers it, which a 0/1 violation would
   * not show (the distances of constraint-based local search, Van Hentenryck and Michel,
   * "Constraint-Based Local Search", MIT Press 2005).
   */
  @Override
  public long violation(ToIntFunction<IntVar> value) {
    int[] v = new int[arity];
    for (int i = 0; i < arity; i++) {
      v[i] = value.applyAsInt(x[i]);
    }
    int best = arity;
    for (int t = 0; t < tupleCount && best > 0; t++) {
      int base = t * arity;
      int missed = 0;
      for (int i = 0; i < arity && missed < best; i++) {
        Restriction r = cells[base + i];
        if (r.isBinary() ? !r.accepts(v[i], v[r.column]) : !r.accepts(v[i])) {
          missed++;
        }
      }
      best = Math.min(best, missed);
    }
    return best;
  }

  // the key of the cells it was computed for, shared by the tables over the same cells
  private KeyIndex key;

  /**
   * The key column of some cells: the values of the key in increasing order and the tuple of each.
   */
  private static final class KeyIndex {
    private final Restriction[] cells;
    private final int column;
    private final int[] values;
    private final int[] tuples;

    KeyIndex(Restriction[] cells, int column, int[] values, int[] tuples) {
      this.cells = cells;
      this.column = column;
      this.values = values;
      this.tuples = tuples;
    }

    // the tuple with the key value, or -1
    int tuple(int value) {
      int i = Arrays.binarySearch(values, value);
      return i < 0 ? -1 : tuples[i];
    }
  }

  /**
   * Finds a key: a column in which every hybrid tuple has a different {@code = v}, when every other
   * column of every tuple is {@code = v} too. Each other column is then a function of the key, as
   * in a row lookup {@code x[j] = t[row, j]} of a constant matrix.
   *
   * @return the column of the key, or -1 if there is none.
   */
  public int keyColumn() {
    return keyIndex().column;
  }

  private KeyIndex keyIndex() {
    KeyIndex k = key;
    if (k != null && k.cells == cells) {
      return k;
    }
    synchronized (shared) {
      k = shared.key;
      if (k == null || k.cells != cells) {
        k = computeKey(cells, arity, tupleCount);
        if (shared.key == null) {
          shared.key = k;
        }
      }
    }
    key = k;
    return k;
  }

  private static KeyIndex computeKey(Restriction[] cells, int arity, int tupleCount) {
    KeyIndex none = new KeyIndex(cells, -1, null, null);
    for (Restriction r : cells) {
      if (r.kind != Restriction.Kind.EQ) {
        return none;
      }
    }
    long[] packed = new long[tupleCount];
    for (int i = 0; i < arity; i++) {
      for (int t = 0; t < tupleCount; t++) {
        packed[t] = (long) cells[t * arity + i].value << 32 | t;
      }
      Arrays.sort(packed);
      boolean distinct = true;
      for (int t = 1; t < tupleCount && distinct; t++) {
        distinct = packed[t] >> 32 != packed[t - 1] >> 32;
      }
      if (distinct) {
        int[] values = new int[tupleCount];
        int[] tuples = new int[tupleCount];
        for (int t = 0; t < tupleCount; t++) {
          values[t] = (int) (packed[t] >> 32);
          tuples[t] = (int) packed[t];
        }
        return new KeyIndex(cells, i, values, tuples);
      }
    }
    return none;
  }

  /**
   * Returns the value of a column in the tuple with the given key value.
   *
   * @param column the column.
   * @param key the value of the key column, see {@link #keyColumn()}.
   * @param otherwise the value returned when no tuple has the key.
   * @return the value of the column, or otherwise.
   */
  public int keyedValue(int column, int key, int otherwise) {
    KeyIndex k = keyIndex();
    if (k.column < 0) {
      return otherwise;
    }
    int t = k.tuple(key);
    return t < 0 ? otherwise : cells[t * arity + column].value;
  }

  /**
   * Returns the number of hybrid tuples.
   *
   * @return the number of tuples.
   */
  public int tupleCount() {
    return tupleCount;
  }

  /**
   * Returns the number of columns.
   *
   * @return the arity of the table.
   */
  public int columnCount() {
    return arity;
  }

  /**
   * Returns the variable of a column.
   *
   * @param column the column.
   * @return its variable.
   */
  public IntVar column(int column) {
    return x[column];
  }

  /**
   * It checks whether a hybrid tuple accepts a tuple of values.
   *
   * @param tuple the hybrid tuple.
   * @param values the values, one per column.
   * @return true if every restriction of the hybrid tuple holds.
   */
  public static boolean accepts(Restriction[] tuple, int[] values) {
    return accepts(tuple, 0, tuple.length, values);
  }

  private static boolean accepts(Restriction[] cells, int base, int arity, int[] values) {
    for (int i = 0; i < arity; i++) {
      Restriction r = cells[base + i];
      if (r.isBinary() ? !r.accepts(values[i], values[r.column]) : !r.accepts(values[i])) {
        return false;
      }
    }
    return true;
  }

  @Override
  public String toString() {
    StringBuilder s = new StringBuilder(id());
    s.append(" : hybridTable(").append(Arrays.asList(x)).append(", [");
    for (int t = 0; t < tupleCount; t++) {
      s.append(Arrays.toString(Arrays.copyOfRange(cells, t * arity, t * arity + arity)));
      if (t < tupleCount - 1) {
        s.append(", ");
      }
    }
    s.append("])");
    return s.toString();
  }

  /**
   * Removes the tuples that a unary restriction rules out for the current domains, and the columns
   * of fixed variables that no restriction between columns refers to, keeping the tuples that
   * accept the fixed value. A table without columns left holds.
   */
  @Override
  public Optional<List<Constraint>> simplify() {
    if (getClass() != HybridTable.class) {
      return Optional.empty();
    }
    boolean[] removed = new boolean[arity];
    for (int i = 0; i < arity; i++) {
      removed[i] = x[i].singleton();
    }
    for (Restriction r : cells) {
      if (r.isBinary()) {
        removed[r.column] = false;
      }
    }
    for (int t = 0; t < tupleCount; t++) {
      for (int i = 0; i < arity; i++) {
        if (cells[t * arity + i].isBinary()) {
          removed[i] = false;
        }
      }
    }
    int[] position = new int[arity];
    int columns = 0;
    for (int i = 0; i < arity; i++) {
      if (removed[i]) {
        position[i] = -1;
      } else {
        position[i] = columns;
        columns++;
      }
    }
    List<Restriction[]> kept = new ArrayList<>(tupleCount);
    for (int t = 0; t < tupleCount; t++) {
      Restriction[] row = new Restriction[columns];
      boolean possible = true;
      for (int i = 0; i < arity && possible; i++) {
        Restriction r = cells[t * arity + i];
        possible = r.isBinary() || acceptsSome(r, x[i]);
        if (position[i] >= 0) {
          row[position[i]] =
              r.isBinary() ? Restriction.column(r.relation, position[r.column], r.offset) : r;
        }
      }
      if (possible) {
        kept.add(row);
      }
    }
    if (kept.isEmpty() || (kept.size() == tupleCount && columns == arity)) {
      // an empty table cannot be at a fixpoint; leave it to propagation
      return Optional.empty();
    }
    if (columns == 0) {
      return Optional.of(List.of());
    }
    IntVar[] list = new IntVar[columns];
    for (int i = 0; i < arity; i++) {
      if (position[i] >= 0) {
        list[position[i]] = x[i];
      }
    }
    return Optional.of(
        List.of(new HybridTable(list, kept.toArray(new Restriction[0][]), expandBetweenColumns)));
  }

  /**
   * Whether a unary restriction accepts a value of a domain, or the domain is too large to tell.
   */
  private static boolean acceptsSome(Restriction r, IntVar v) {
    if (v.getSize() > SIMPLIFY_ENUMERATION_LIMIT) {
      return true;
    }
    for (ValueEnumeration e = v.domain.valueEnumeration(); e.hasMoreElements(); ) {
      if (r.accepts(e.nextElement())) {
        return true;
      }
    }
    return false;
  }

  @Override
  public HybridTable copy(VarMap map) {
    return new HybridTable(this, map);
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    return explanation().explain(trail, entry, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return explanation().explainFailure(trail, out);
  }

  /**
   * Writes the table with a literal per tuple: a tuple implies each of its restrictions on the
   * values of the root domains and one of the values each accepts, holds when they all do, each
   * value needs a tuple that accepts it, and some tuple holds. Unit propagation on them gives
   * domain consistency. Restrictions between columns are not written.
   */
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != HybridTable.class) {
      return false;
    }
    for (int k = 0; k < cells.length; k++) {
      if (cells[k].isBinary()) {
        return false;
      }
    }
    String[] tuple = new String[tupleCount];
    List<IntDomain> domains = new ArrayList<>();
    int[][] values = new int[arity][];
    for (int i = 0; i < arity; i++) {
      domains.add(model.domain(x[i]));
      values[i] = domainValues(domains.get(i));
    }
    Map<Long, List<String>> support = new HashMap<>();
    for (int t = 0; t < tupleCount; t++) {
      String lit = model.auxiliary();
      tuple[t] = lit;
      // the tuple holds when each cell accepts its value, so that a solution fixes lit
      List<String> holds = new ArrayList<>();
      holds.add(lit);
      for (int i = 0; i < arity; i++) {
        Restriction r = cells[t * arity + i];
        if (r.kind == Restriction.Kind.ANY) {
          for (int v : values[i]) {
            support.computeIfAbsent(key(i, v), k -> new ArrayList<>()).add(lit);
          }
          continue;
        }
        // the accepted values: lit implies the bounds of them and excludes the others between
        List<Integer> accepted = accepted(r, values[i]);
        if (accepted.isEmpty()) {
          model.clause(PbModel.not(lit));
          holds = null;
          break;
        }
        int lo = accepted.get(0);
        int hi = accepted.get(accepted.size() - 1);
        String above = hi >= domains.get(i).max() ? "0" : model.atLeast(x[i], hi + 1);
        model.clause(PbModel.not(lit), model.atLeast(x[i], lo));
        model.clause(PbModel.not(lit), PbModel.not(above));
        holds.add(PbModel.not(model.atLeast(x[i], lo)));
        holds.add(above);
        // the domain values strictly between lo and hi that the restriction rejects
        for (int k = Arrays.binarySearch(values[i], lo) + 1;
            k < values[i].length && values[i][k] < hi;
            k++) {
          int v = values[i][k];
          if (!r.accepts(v)) {
            model.clause(PbModel.not(lit), PbModel.not(model.equalTo(x[i], v)));
            holds.add(model.equalTo(x[i], v));
          }
        }
        // lit also implies one of the accepted values, which rules the tuple out by unit
        // propagation once they are removed one by one
        String[] one = new String[accepted.size() + 1];
        one[0] = PbModel.not(lit);
        for (int k = 0; k < accepted.size(); k++) {
          int v = accepted.get(k);
          one[k + 1] = model.equalTo(x[i], v);
          support.computeIfAbsent(key(i, v), key -> new ArrayList<>()).add(lit);
        }
        model.clause(one);
      }
      if (holds != null) {
        model.clause(holds.toArray(new String[0]));
      }
    }
    model.clause(tuple);
    for (int i = 0; i < arity; i++) {
      for (ValueEnumeration e = domains.get(i).valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        List<String> s = support.getOrDefault(key(i, v), List.of());
        String[] c = new String[s.size() + 1];
        c[0] = PbModel.not(model.equalTo(x[i], v));
        for (int k = 0; k < s.size(); k++) {
          c[k + 1] = s.get(k);
        }
        model.clause(c);
      }
    }
    return true;
  }

  private static int[] domainValues(IntDomain d) {
    int[] values = new int[d.getSize()];
    int k = 0;
    for (ValueEnumeration e = d.valueEnumeration(); e.hasMoreElements(); ) {
      values[k++] = e.nextElement();
    }
    return values;
  }

  /**
   * The values of a column's sorted domain that a unary restriction accepts, in increasing order.
   * An EQ or IN restriction looks its values up in the domain instead of scanning it, since tables
   * of many tuples on wide domains are mostly made of them.
   */
  private static List<Integer> accepted(Restriction r, int[] domain) {
    List<Integer> accepted = new ArrayList<>();
    if (r.kind == Restriction.Kind.EQ) {
      if (Arrays.binarySearch(domain, r.value) >= 0) {
        accepted.add(r.value);
      }
    } else if (r.kind == Restriction.Kind.IN) {
      for (int v : r.values) {
        if (Arrays.binarySearch(domain, v) >= 0) {
          accepted.add(v);
        }
      }
    } else {
      for (int v : domain) {
        if (r.accepts(v)) {
          accepted.add(v);
        }
      }
    }
    return accepted;
  }

  /**
   * Whether the restriction of a tuple on a column accepts a value. A restriction between columns
   * accepts every value here; {@link #hasColumnRestrictions} tells whether there is one.
   *
   * @param t the tuple
   * @param column the column
   * @param v the value
   * @return true when the restriction accepts v
   */
  public boolean cellAccepts(int t, int column, int v) {
    return cells[t * arity + column].accepts(v);
  }

  /**
   * The tuples of values of a table whose every cell is one value, reduced to those valid on the
   * current domains, without duplicates; null when a cell is not a single value.
   *
   * @return the valid tuples, or null
   */
  public int[][] validPlainTuples() {
    List<int[]> out = new ArrayList<>();
    java.util.Set<List<Integer>> seen = new java.util.HashSet<>();
    for (int t = 0; t < tupleCount; t++) {
      int[] v = new int[arity];
      boolean valid = true;
      for (int i = 0; i < arity; i++) {
        Restriction r = cells[t * arity + i];
        if (r.kind != Restriction.Kind.EQ) {
          return null;
        }
        v[i] = r.value;
        valid &= x[i].domain.contains(v[i]);
      }
      if (valid) {
        List<Integer> key = new ArrayList<>(arity);
        for (int a : v) {
          key.add(a);
        }
        if (seen.add(key)) {
          out.add(v);
        }
      }
    }
    return out.toArray(new int[0][]);
  }

  /**
   * Whether some tuple restricts a column by another column.
   *
   * @return true when a restriction is between columns
   */
  public boolean hasColumnRestrictions() {
    for (Restriction r : cells) {
      if (r.isBinary()) {
        return true;
      }
    }
    return false;
  }

  private static long key(int column, int value) {
    return ((long) column << 32) | (value & 0xFFFFFFFFL);
  }

  private TableExplanation explanation() {
    if (explanation == null) {
      explanation = new TableExplanation(this);
    }
    return explanation;
  }

  /**
   * It adds to a set the tuples whose restriction on column i accepts a value class meeting [lo,
   * hi]: every tuple that may allow a value of the range.
   *
   * @param i the column
   * @param lo the smallest value of the range
   * @param hi the largest value of the range
   * @param set the set of tuples, as a bit-set of the tuple indexes
   * @param classLimit the most classes united
   * @return false when the range meets more classes than classLimit, and nothing was added
   */
  boolean addCandidates(int i, int lo, int hi, long[] set, int classLimit) {
    int first = classOf(i, lo);
    int last = classOf(i, hi);
    if (last - first >= classLimit) {
      return false;
    }
    for (int c = first; c <= last; c++) {
      long[] s = supports[i][c];
      if (s != null) {
        for (int w = 0; w < words; w++) {
          set[w] |= s[w];
        }
      } else if (sparseStart[i] != null) {
        int[] ws = sparseWord[i];
        long[] bs = sparseBits[i];
        for (int k = sparseStart[i][c]; k < sparseStart[i][c + 1]; k++) {
          set[ws[k]] |= bs[k];
        }
      }
    }
    return true;
  }
}
