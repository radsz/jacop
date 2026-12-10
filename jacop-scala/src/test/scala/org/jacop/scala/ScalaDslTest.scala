/*
 * ScalaDslTest.scala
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

package org.jacop.scala

import org.jacop.constraints.PrimitiveConstraint
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Test

import scala.util.Random

/**
  * Tests of the Scala DSL: models built with its operators and search methods are compared with a
  * brute-force enumeration of the same relation.
  */
class ScalaDslTest extends jacop {

  type CoreIntVar = org.jacop.core.IntVar

  private def fresh(): Unit = {
    setModel(new Model())
    allSolutions = false
    limitOnSolutions = -1
    timeOutValue = -1
    recordSolutions = false
  }

  private def countAll(vs: List[CoreIntVar]): Int = {
    var n = 0
    satisfyAll(search(vs, input_order, indomain_min), () => n += 1)
    allSolutions = false
    n
  }

  /** An operation on variables whose saturated bounds pass MAX_INT gives a result within JaCoP's range. */
  @Test
  def arithmeticOnLargeDomains(): Unit = {
    fresh()
    val x0 = new IntVar("x0", -1, 0)
    val x1 = new IntVar("x1", -1, 0)
    // abs and div give variables over MIN_INT..MAX_INT; their product had an empty domain
    abs(x1) * (x0 div x1)
    assertEquals(2, countAll(List[CoreIntVar](x0, x1)))

    fresh()
    val x = new IntVar("x", -2, 2)
    // abs(x) * 3 had bounds beyond MIN_INT..MAX_INT and the next operation overflowed
    val y = abs(x) * 3 + 2
    y #= 8
    assertEquals(2, countAll(List[CoreIntVar](x)))

    fresh()
    val z = new IntVar("z", 0, 3)
    val t = new BoolVar("t")
    // (0 div z) * (z + z) > 0 never holds, but was reified as true
    (((0 div z) * (z + z)) #> 0) <=> t
    assertEquals(3, countAll(List[CoreIntVar](z, t)))
  }

  type Env = Array[Int]

  /**
    * Random small models of arithmetic expressions, comparisons, reifications, implications and Boolean
    * operators, compared with a brute-force count of their solutions.
    */
  @Test
  def randomExpressionsMatchBruteForce(): Unit = {
    val runs = Integer.getInteger("scala.dsl.fuzz.runs", 2000)
    for (run <- 0 until runs) {
      val seed = 1000L + run
      val rnd = new Random(seed)
      fresh()
      val nv = 2 + rnd.nextInt(2)
      val lo = Array.fill(nv)(-3 + rnd.nextInt(4))
      val hi = lo.map(l => l + rnd.nextInt(5))
      val xs = Array.tabulate(nv)(i => new IntVar("x" + i, lo(i), hi(i)))
      val nb = 2
      val bs = Array.tabulate(nb)(i => new BoolVar("b" + i))

      def leaf(): (CoreIntVar, Env => Option[Int], String) = {
        if (rnd.nextInt(5) == 0) {
          val c = -3 + rnd.nextInt(7)
          (intToIntVar(c), _ => Some(c), c.toString)
        } else {
          val i = rnd.nextInt(nv)
          (xs(i), e => Some(e(i)), "x" + i)
        }
      }

      def expr(d: Int): (CoreIntVar, Env => Option[Int], String) = {
        if (d == 0 || rnd.nextInt(3) == 0) return leaf()
        val (a, fa, sa) = expr(d - 1)
        val av = a.asInstanceOf[IntVar]
        rnd.nextInt(10) match {
          case 0 =>
            val (b, fb, sb) = expr(d - 1)
            (av + b, e => for (p <- fa(e); q <- fb(e)) yield p + q, s"($sa+$sb)")
          case 1 =>
            val (b, fb, sb) = expr(d - 1)
            (av - b, e => for (p <- fa(e); q <- fb(e)) yield p - q, s"($sa-$sb)")
          case 2 =>
            val (b, fb, sb) = expr(d - 1)
            (av * b, e => for (p <- fa(e); q <- fb(e)) yield p * q, s"($sa*$sb)")
          case 3 =>
            val (b, fb, sb) = expr(d - 1)
            if (b.min == 0 && b.max == 0) (a, (e: Env) => fb(e).flatMap(_ => fa(e)), sa)
            else (av div b, e => for (p <- fa(e); q <- fb(e); if q != 0) yield p / q, s"($sa div $sb)")
          case 4 =>
            val (b, fb, sb) = expr(d - 1)
            if (b.min == 0 && b.max == 0) (a, (e: Env) => fb(e).flatMap(_ => fa(e)), sa)
            else (av mod b, e => for (p <- fa(e); q <- fb(e); if q != 0) yield p % q, s"($sa mod $sb)")
          case 5 =>
            val c = -3 + rnd.nextInt(7)
            (av + c, e => fa(e).map(_ + c), s"($sa+$c)")
          case 6 =>
            val c = -3 + rnd.nextInt(7)
            (av - c, e => fa(e).map(_ - c), s"($sa-$c)")
          case 7 =>
            val c = -3 + rnd.nextInt(7)
            (av * c, e => fa(e).map(_ * c), s"($sa*$c)")
          case 8 => (-av, e => fa(e).map(-_), s"(-$sa)")
          case _ => (abs(av), e => fa(e).map(v => Math.abs(v)), s"abs($sa)")
        }
      }

      def rel(): (PrimitiveConstraint, Env => Option[Boolean], String) = {
        val (a, fa, sa) = expr(2)
        val av = a.asInstanceOf[IntVar]
        val useC = rnd.nextInt(3) == 0
        val c = -3 + rnd.nextInt(7)
        val (b, fb, sb) = if (useC) (null, (_: Env) => Some(c), c.toString) else expr(2)
        val k = rnd.nextInt(6)
        val pc: PrimitiveConstraint = (k, useC) match {
          case (0, true) => av #= c
          case (0, false) => av #= b
          case (1, true) => av #\= c
          case (1, false) => av #\= b
          case (2, true) => av #< c
          case (2, false) => av #< b
          case (3, true) => av #<= c
          case (3, false) => av #<= b
          case (4, true) => av #> c
          case (4, false) => av #> b
          case (5, true) => av #>= c
          case _ => av #>= b
        }
        val ops = Array("=", "!=", "<", "<=", ">", ">=")
        val fr: Env => Option[Boolean] = e =>
          for (p <- fa(e); q <- fb(e)) yield k match {
            case 0 => p == q
            case 1 => p != q
            case 2 => p < q
            case 3 => p <= q
            case 4 => p > q
            case _ => p >= q
          }
        (pc, fr, s"$sa ${ops(k)} $sb")
      }

      val forms = scala.collection.mutable.ArrayBuffer[(Env => Option[Boolean], String)]()
      val nc = 1 + rnd.nextInt(2)
      for (_ <- 0 until nc) {
        val bi = rnd.nextInt(nb)
        val bo = nv + bi
        rnd.nextInt(8) match {
          case 0 | 1 =>
            val (_, f, s) = rel()
            forms += ((f, s))
          case 2 =>
            val (pc, f, s) = rel()
            pc <=> bs(bi)
            forms += ((e => f(e).map(_ == (e(bo) == 1)), s"($s) <=> b$bi"))
          case 3 =>
            val bb = bs(bi)
            val (pc, f, s) = rel()
            bb <=> pc
            forms += ((e => f(e).map(_ == (e(bo) == 1)), s"b$bi <=> ($s)"))
          case 4 =>
            val bb = bs(bi)
            val (pc, f, s) = rel()
            bb -> pc
            forms += ((e => f(e).map(v => e(bo) == 0 || v), s"b$bi -> ($s)"))
          case 5 =>
            val (p1, f1, s1) = rel()
            val (p2, f2, s2) = rel()
            OR(p1, p2) <=> bs(bi)
            forms += ((e => for (u <- f1(e); v <- f2(e)) yield (u || v) == (e(bo) == 1), s"OR($s1, $s2) <=> b$bi"))
          case 6 =>
            val (p1, f1, s1) = rel()
            val (p2, f2, s2) = rel()
            AND(p1, NOT(p2))
            forms += ((e => for (u <- f1(e); v <- f2(e)) yield u && !v, s"AND($s1, NOT($s2))"))
          case _ =>
            val o = rnd.nextInt(3)
            val b2 = bs(1 - bi)
            val r = o match {
              case 0 => bs(bi) /\ b2
              case 1 => bs(bi) \/ b2
              case _ => bs(bi) xor b2
            }
            val t = new BoolVar()
            val (pc, f, s) = rel()
            pc <=> t
            r #= t
            forms += ((e =>
              f(e).map { v =>
                val p = e(bo) == 1
                val q = e(nv + 1 - bi) == 1
                v == (o match {
                  case 0 => p && q
                  case 1 => p || q
                  case _ => p ^ q
                })
              }, s"(b$bi op$o b${1 - bi}) == ($s)"))
        }
      }

      // a subexpression that is undefined (division by zero) removes the assignment even under a reification
      var expected = 0
      val env = new Array[Int](nv + nb)
      def enumerate(i: Int): Unit = {
        if (i == nv + nb) {
          if (forms.forall(_._1(env).getOrElse(false))) expected += 1
        } else if (i < nv) {
          for (v <- lo(i) to hi(i)) {
            env(i) = v
            enumerate(i + 1)
          }
        } else {
          for (v <- 0 to 1) {
            env(i) = v
            enumerate(i + 1)
          }
        }
      }
      enumerate(0)

      val found = countAll(xs.toList ++ bs.toList)
      assertEquals(expected, found, s"seed $seed, domains ${lo.zip(hi).mkString(",")}: ${forms.map(_._2).mkString("; ")}")
    }
  }

  /** A reification or implication whose Boolean argument posts constraints of its own keeps them. */
  @Test
  def reifyWithExpressionArgument(): Unit = {
    fresh()
    val x = new IntVar("x", 1, 4)
    val b = new BoolVar("b")
    // ~b posted its constraint after x #= 3, and <=> dropped it instead of x #= 3
    (x #= 3) <=> ~b
    assertEquals(4, countAll(List[CoreIntVar](x, b)))

    fresh()
    val y = new IntVar("y", 1, 4)
    val c = new BoolVar("c")
    val d = new BoolVar("d")
    (y #= 3) <=> (c /\ d)
    assertEquals(10, countAll(List[CoreIntVar](y, c, d)))

    fresh()
    val z = new IntVar("z", 1, 4)
    val e = new BoolVar("e")
    val f = new BoolVar("f")
    val g = new BoolVar("g")
    // a constraint posted between the reified one and the operator is kept
    val pc = z #> 2
    f #= g
    e <=> pc
    assertEquals(8, countAll(List[CoreIntVar](z, e, f, g)))
  }

  /** satisfyAll_seq with a solution printer finds all solutions of the sequence of searches. */
  @Test
  def satisfyAllSeqWithPrinter(): Unit = {
    fresh()
    val x = new IntVar("x", 1, 3)
    val y = new IntVar("y", 1, 3)
    x #\= y
    var n = 0
    satisfyAll_seq(List(search(List(x), input_order, indomain_min), search(List(y), input_order, indomain_min)), () => n += 1)
    allSolutions = false
    assertEquals(6, n)

    fresh()
    val z = new IntVar("z", 1, 3)
    n = 0
    satisfyAll_seq(List(search(List(z), input_order, indomain_min)), () => n += 1)
    allSolutions = false
    assertEquals(3, n)
  }

  /** satisfyAll and satisfyAll_seq do not make a later satisfy or satisfy_seq search for all solutions. */
  @Test
  def satisfyAfterSatisfyAll(): Unit = {
    fresh()
    val x = new IntVar("x", 1, 3)
    var n = 0
    satisfyAll(search(List(x), input_order, indomain_min), () => n += 1)
    assertEquals(3, n)

    setModel(new Model())
    val y = new IntVar("y", 1, 3)
    n = 0
    satisfy(search(List(y), input_order, indomain_min), () => n += 1)
    assertEquals(1, n)

    setModel(new Model())
    val z = new IntVar("z", 1, 3)
    n = 0
    satisfyAll_seq(List(search(List(z), input_order, indomain_min)), () => n += 1)
    assertEquals(3, n)

    setModel(new Model())
    val w = new IntVar("w", 1, 3)
    n = 0
    satisfy_seq(List(search(List(w), input_order, indomain_min)), () => n += 1)
    assertEquals(1, n)
  }

  /** linear posts the weighted float sum of a list of float variables. */
  @Test
  def linearFloat(): Unit = {
    fresh()
    val a = new FloatVar("a", 0.0, 10.0)
    val b = new FloatVar("b", 0.0, 10.0)
    // the list was cast to an array: ClassCastException
    linear(List(a, b), Array(1.0, 2.0), 4.0)
    a #= 2.0
    getModel.imposeAllConstraints()
    assertEquals(true, getModel.consistency())
    assertEquals(1.0, b.min(), 1e-6)
    assertEquals(1.0, b.max(), 1e-6)
  }

  /** valueprocede posts value_precede(s, t, x) on a list of variables. */
  @Test
  def valuePrecede(): Unit = {
    fresh()
    val x = Array.tabulate(3)(i => new IntVar("v" + i, 1, 3))
    // the array was cast from Array[Array[IntVar]] to Array[IntVar]: ClassCastException
    valueprocede(x, 1, 2)
    // brute force: some 1 occurs before the first 2 whenever 2 occurs
    var expected = 0
    for (a <- 1 to 3; b <- 1 to 3; c <- 1 to 3) {
      val v = List(a, b, c)
      val first2 = v.indexOf(2)
      if (first2 < 0 || v.take(first2).contains(1)) expected += 1
    }
    assertEquals(expected, countAll(x.toList))
  }

  /** softAlldifferent posts the number of variables to change to make the variables all different. */
  @Test
  def softAlldifferentCost(): Unit = {
    fresh()
    val x = Array.tabulate(3)(i => new IntVar("x" + i, 1, 3))
    val cost = new IntVar("cost", 0, 3)
    // SoftAlldifferent rejected the VALUE_BASED measure: UnsupportedOperationException
    softAlldifferent(x, cost)
    // each of the 27 assignments has one cost: 3 - (number of distinct values)
    assertEquals(27, countAll(x.toList :+ cost))
    fresh()
    val y = Array.tabulate(3)(i => new IntVar("y" + i, 1, 3))
    val c = new IntVar("c", 1, 1)
    softAlldifferent(y, c)
    // two distinct values: 3 values for the pair, 2 for the other, 3 positions of the other
    assertEquals(18, countAll(y.toList :+ c))
  }

  /** maximize of a float cost finds a cost above MAX_INT. */
  @Test
  def maximizeLargeFloatCost(): Unit = {
    fresh()
    val p = precision()
    try {
      setPrecision(1e6)
      val f = new FloatVar("f", 2.5e9, 2.6e9)
      // the negated cost was a FloatVar over MIN_INT..MAX_INT: no solution
      val found = maximize(search_float(List(f), input_order), f)
      assertEquals(true, found)
      assertEquals(2.6e9, f.max(), 1e7)
    } finally {
      setPrecision(p)
    }
  }

  /** numberSolutions limits the solutions of satisfy_seq and minimize_seq, with or without printers. */
  @Test
  def sequenceSearchesKeepTheSolutionLimitWithoutPrinters(): Unit = {
    fresh()
    val x = new IntVar("x", 1, 3)
    val y = new IntVar("y", 1, 3)
    numberSolutions(2)
    allSolutions = true
    // the limit was set only on the branch with printers: all 9 solutions were found
    satisfy_seq(List(search(List(x), input_order, indomain_min), search(List(y), input_order, indomain_min)))
    allSolutions = false
    assertEquals(2, labels(1).getSolutionListener().solutionsNo())

    fresh()
    val p = new IntVar("p", 1, 3)
    val q = new IntVar("q", 1, 3)
    numberSolutions(2)
    var n = 0
    // with a printer the last search stopped at the limit, but the first one went on
    satisfyAll_seq(List(search(List(p), input_order, indomain_min), search(List(q), input_order, indomain_min)), () => n += 1)
    allSolutions = false
    assertEquals(2, n)

    fresh()
    val u = new IntVar("u", 1, 3)
    val v = new IntVar("v", 1, 3)
    val cost = new IntVar("cost", -10, 10)
    cost #= u * 0 - v
    numberSolutions(2)
    // the search stops at the second improving solution (v = 2); it stopped at the first one
    minimize_seq(List(search(List(u), input_order, indomain_min), search(List(v), input_order, indomain_min)), cost)
    assertEquals(-2, cost.value())
  }

  /** OR, AND and NOT accept a constraint that is no longer pending, or that occurs twice. */
  @Test
  def logicalOperatorsAcceptConstraintsNotPending(): Unit = {
    fresh()
    val x = new IntVar("x", 0, 3)
    val y = new IntVar("y", 0, 3)
    val c = x #= 1
    val d = y #= 2
    val e = x #= 3
    // c was removed from the pending list by the first OR: the second threw IndexOutOfBoundsException
    OR(c, d)
    OR(c, e)
    // brute force: (x = 1 or y = 2) and (x = 1 or x = 3)
    var expected = 0
    for (a <- 0 to 3; b <- 0 to 3) if ((a == 1 || b == 2) && (a == 1 || a == 3)) expected += 1
    assertEquals(expected, countAll(List[CoreIntVar](x, y)))

    fresh()
    val z = new IntVar("z", 0, 3)
    val f = z #= 1
    // a constraint listed twice
    AND(f, f)
    assertEquals(1, countAll(List[CoreIntVar](z)))

    fresh()
    val w = new IntVar("w", 0, 3)
    // a constraint built outside the DSL was never pending
    NOT(new org.jacop.constraints.XeqC(w, 2))
    OR(List[PrimitiveConstraint](new org.jacop.constraints.XeqC(w, 0), new org.jacop.constraints.XeqC(w, 1)))
    assertEquals(2, countAll(List[CoreIntVar](w)))
  }

  /** Two nodes of a network with the same name and balance are two nodes. */
  @Test
  def networkKeepsNodesWithEqualNameAndBalanceApart(): Unit = {
    fresh()
    val net = new network
    val source = node("s", 2)
    val t1 = node("t", 0)
    val t2 = node("t", 0)
    val sink1 = node("k1", -1)
    val sink2 = node("k2", -1)
    net + source + t1 + t2 + sink1 + sink2
    val x = Array.tabulate(4)(i => new IntVar("x" + i, 0, 2))
    // the nodes were the keys of a map by value: the arcs of t1 went to t2, which merged them
    net.arc(source, t1, 0, x(0))
    net.arc(t1, sink1, 0, x(1))
    net.arc(source, t2, 0, x(2))
    net.arc(t2, sink2, 0, x(3))
    net.cost(new IntVar("cost", 0, 0))
    network_flow(net)
    // one unit through each transit node
    assertEquals(1, countAll(x.toList))
  }
}
