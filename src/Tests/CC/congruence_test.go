/**
* Copyright 2022 by the authors (see AUTHORS).
*
* Goéland is an automated theorem prover for first order logic.
*
* This software is governed by the CeCILL license under French law and
* abiding by the rules of distribution of free software.  You can  use,
* modify and/ or redistribute the software under the terms of the CeCILL
* license as circulated by CEA, CNRS and INRIA at the following URL
* "http://www.cecill.info".
*
* As a counterpart to the access to the source code and  rights to copy,
* modify and redistribute granted by the license, users are provided only
* with a limited warranty  and the software's author,  the holder of the
* economic rights,  and the successive licensors  have only  limited
* liability.
*
* In this respect, the user's attention is drawn to the risks associated
* with loading,  using,  modifying and/or developing or reproducing the
* software by the user in light of its specific status of free software,
* that may mean  that it is complicated to manipulate,  and  that  also
* therefore means  that it is reserved for developers  and  experienced
* professionals having in-depth computer knowledge. Users are therefore
* encouraged to load and test the software's suitability as regards their
* requirements in conditions enabling the security of their systems and/or
* data to be ensured and,  more generally, to use and operate it in the
* same conditions as regards security.
*
* The fact that you are presently reading this means that you have had
* knowledge of the CeCILL license and that you accept its terms.
**/

package tests_cc

import (
	"fmt"
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Mods/equality/cc"
)

func cst(name string) AST.Term {
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.NewList[AST.Term]())
}

func fn(name string, args ...AST.Term) AST.Term {
	l := Lib.NewList[AST.Term]()
	l.Append(args...)
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), l)
}

func pred(name string, args ...AST.Term) AST.Form {
	l := Lib.NewList[AST.Term]()
	l.Append(args...)
	return AST.MakerPred(AST.MakerId(name), Lib.NewList[AST.Ty](), l)
}

func eq(l, r AST.Term) AST.Form {
	args := Lib.NewList[AST.Term]()
	args.Append(l, r)
	return AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), args)
}

func not(f AST.Form) AST.Form { return AST.MakerNot(f) }

func branch(forms ...AST.Form) Lib.List[AST.Form] {
	l := Lib.NewList[AST.Form]()
	l.Append(forms...)
	return l
}

func TestTransitivityOfEquality(t *testing.T) {
	c := cc.NewClosure()
	c.Assert(cst("a"), cst("b"))
	c.Assert(cst("b"), cst("c"))
	if !c.Equivalent(cst("a"), cst("c")) {
		t.Fatal("a = b and b = c should give a = c")
	}
	if c.Equivalent(cst("a"), cst("d")) {
		t.Fatal("a and d are unrelated")
	}
}

func TestCongruence(t *testing.T) {
	c := cc.NewClosure()
	c.Add(fn("f", cst("a")))
	c.Add(fn("f", cst("b")))
	c.Assert(cst("a"), cst("b"))
	if !c.Equivalent(fn("f", cst("a")), fn("f", cst("b"))) {
		t.Fatal("a = b should give f(a) = f(b)")
	}
}

// Congruence fires on nested terms and on arguments merged after registration.
func TestDeepCongruence(t *testing.T) {
	c := cc.NewClosure()
	left := fn("g", fn("f", cst("a")), cst("c"))
	right := fn("g", fn("f", cst("b")), cst("d"))
	c.Add(left)
	c.Add(right)
	c.Assert(cst("a"), cst("b"))
	if c.Equivalent(left, right) {
		t.Fatal("c = d has not been asserted yet")
	}
	c.Assert(cst("c"), cst("d"))
	if !c.Equivalent(left, right) {
		t.Fatal("a = b and c = d should give g(f(a),c) = g(f(b),d)")
	}
}

// A term with a metavariable is rejected, not treated as a constant.
func TestNonGroundTermsAreRejected(t *testing.T) {
	c := cc.NewClosure()
	meta := AST.MakerMeta("X", 1, AST.TIndividual())
	if _, ok := c.Add(fn("f", meta)); ok {
		t.Fatal("f(X) is not ground and must not be added")
	}
	if c.Assert(meta, cst("a")) {
		t.Fatal("X = a is not a ground equality and must not be asserted")
	}
}

func TestGroundContradictionOnDisequality(t *testing.T) {
	// a = b, b = c, a != c
	b := branch(eq(cst("a"), cst("b")), eq(cst("b"), cst("c")), not(eq(cst("a"), cst("c"))))
	if !cc.GroundContradiction(b) {
		t.Fatal("a = b, b = c and a != c is contradictory")
	}
}

func TestGroundContradictionOnComplementaryLiterals(t *testing.T) {
	// a = b, p(a), ~p(b)
	b := branch(eq(cst("a"), cst("b")), pred("p", cst("a")), not(pred("p", cst("b"))))
	if !cc.GroundContradiction(b) {
		t.Fatal("a = b, p(a) and ~p(b) is contradictory")
	}
}

func TestNoSpuriousContradiction(t *testing.T) {
	// a = b, p(a), ~p(c): nothing forces c to be a or b.
	b := branch(eq(cst("a"), cst("b")), pred("p", cst("a")), not(pred("p", cst("c"))))
	if cc.GroundContradiction(b) {
		t.Fatal("a = b, p(a) and ~p(c) is satisfiable")
	}
}

// A contradiction that needs a metavariable instantiated is left to superposition.
func TestNonGroundContradictionIsNotReported(t *testing.T) {
	meta := AST.MakerMeta("X", 1, AST.TIndividual())
	b := branch(eq(cst("a"), cst("b")), pred("p", cst("a")), not(pred("p", meta)))
	if cc.GroundContradiction(b) {
		t.Fatal("closing on p(a) vs ~p(X) needs X |-> a and is not a ground contradiction")
	}
}

// Long chains of equalities stay cheap.
func TestLongChain(t *testing.T) {
	forms := []AST.Form{}
	for i := 0; i < 200; i++ {
		forms = append(forms, eq(cst(fmt.Sprintf("a%d", i)), cst(fmt.Sprintf("a%d", i+1))))
	}
	forms = append(forms, pred("p", cst("a0")), not(pred("p", cst("a200"))))
	if !cc.GroundContradiction(branch(forms...)) {
		t.Fatal("a chain of 200 equalities should close the branch")
	}
}

// A term added after an equality still meets its congruence class (simple-equality_2).
func TestCongruenceOfTermsAddedAfterAnEquality(t *testing.T) {
	c := cc.NewClosure()
	c.Assert(cst("a"), fn("f", cst("a")))
	f4 := fn("f", fn("f", fn("f", fn("f", cst("a")))))
	c.Add(f4) // after the equality: the order that used to lose the congruence
	if !c.Equivalent(cst("a"), f4) {
		t.Fatal("a = f(a) should give a = f(f(f(f(a)))), whatever the order the terms come in")
	}
}

func TestGroundContradictionWithTermsAfterTheEquality(t *testing.T) {
	a := cst("a")
	f4 := fn("f", fn("f", fn("f", fn("f", a))))
	if !cc.GroundContradiction(branch(eq(a, fn("f", a)), pred("p", a), not(pred("p", f4)))) {
		t.Fatal("a = f(a), p(a), ~p(f(f(f(f(a))))) is contradictory")
	}
}
