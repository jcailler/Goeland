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

package tests_subst

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Unif"
)

func app(name string, arg AST.Term) AST.Term {
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.MkListV(arg))
}

func bindings(pairs ...[2]any) Unif.Substitutions {
	s := Unif.MakeEmptySubstitution()
	for _, b := range pairs {
		s.Set(b[0].(AST.Meta), b[1].(AST.Term))
	}
	return s
}

// X = X unifies and binds nothing.
func TestAMetavariableUnifiesWithItself(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())

	res := Unif.AddUnification(x, x, Unif.MakeEmptySubstitution())
	if res.Equals(Unif.Failure()) {
		t.Fatal("X and X do not unify")
	}
	if !res.IsEmpty() {
		t.Fatalf("X = X binds something: %s", res.ToString())
	}
}

// The same under a binding of X: the binding in force is the answer.
func TestAMetavariableUnifiesWithItselfUnderABinding(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())

	res := Unif.AddUnification(x, x, bindings([2]any{x, fn("a")}))
	if res.Equals(Unif.Failure()) {
		t.Fatal("X and X do not unify under X |-> a")
	}
	if v, _ := res.Get(x); v == nil || !v.Equals(fn("a")) || len(res) != 1 {
		t.Fatalf("X = X under X |-> a gives %s, want { X |-> a }", res.ToString())
	}
}

// Eliminate drops an identity binding instead of failing the whole substitution.
func TestEliminateDropsAnIdentityBinding(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())
	y := AST.MakerMeta("Y", -1, AST.TIndividual())

	s := bindings([2]any{x, x}, [2]any{y, fn("a")})
	Unif.Eliminate(&s)
	if s.Equals(Unif.Failure()) {
		t.Fatal("{ X |-> X, Y |-> a } eliminates to a failure")
	}
	if v, _ := s.Get(y); v == nil || !v.Equals(fn("a")) || len(s) != 1 {
		t.Fatalf("{ X |-> X, Y |-> a } eliminates to %s, want { Y |-> a }", s.ToString())
	}
}

// { X |-> Y, Y |-> X } says X = Y twice.
func TestTwoMetavariablesBoundToEachOtherAreOneEquation(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())
	y := AST.MakerMeta("Y", -1, AST.TIndividual())

	s := bindings([2]any{x, y}, [2]any{y, x})
	Unif.Eliminate(&s)
	if s.Equals(Unif.Failure()) {
		t.Fatal("{ X |-> Y, Y |-> X } eliminates to a failure")
	}
	vx, _ := s.Get(x)
	vy, _ := s.Get(y)
	if len(s) != 1 || !(vx != nil && vx.Equals(y) || vy != nil && vy.Equals(x)) {
		t.Fatalf("{ X |-> Y, Y |-> X } eliminates to %s, want X = Y once", s.ToString())
	}
}

// A real cycle is still refused, directly or through another binding.
func TestACycleThroughAFunctionIsStillRefused(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())
	y := AST.MakerMeta("Y", -1, AST.TIndividual())

	if res := Unif.AddUnification(x, app("f", x), Unif.MakeEmptySubstitution()); !res.Equals(Unif.Failure()) {
		t.Fatalf("X = f(X) unifies as %s", res.ToString())
	}
	s := bindings([2]any{x, app("f", y)}, [2]any{y, x})
	Unif.Eliminate(&s)
	if !s.Equals(Unif.Failure()) {
		t.Fatalf("{ X |-> f(Y), Y |-> X } eliminates to %s, want a failure", s.ToString())
	}
}

// A substitution carrying the failure marker stays a failure.
func TestEliminateKeepsTheFailureMarker(t *testing.T) {
	AST.Init()
	z := AST.MakerMeta("Z", -1, AST.TIndividual())

	s := Unif.Failure()
	s = append(s, Unif.MakeSubstitution(z, fn("d")))
	Unif.Eliminate(&s)
	if !s.Equals(Unif.Failure()) {
		t.Fatalf("a substitution carrying the failure marker eliminates to %s", s.ToString())
	}
}
