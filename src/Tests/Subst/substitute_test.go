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
	"github.com/GoelandProver/Goeland/Core"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Unif"
)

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

func substOf(m AST.Meta, t AST.Term) Lib.List[Unif.MixedSubstitution] {
	res := Lib.NewList[Unif.MixedSubstitution]()
	res.Append(Unif.MkMixedFromSubst(Unif.MakeSubstitution(m, t)))
	return res
}

// Applying {X |-> a} replaces every X, including repeated ones.
func TestSubstitutionReplacesRepeatedOccurrencesInATerm(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a := fn("a")

	got := fn("sk", x, x, fn("g", x)).ReplaceAllSubTerm(x, a)
	want := fn("sk", a, a, fn("g", a))

	if !got.Equals(want) {
		t.Fatalf("sk(X,X,g(X)) with X |-> a: got %v", got.ToString())
	}
}

// Same, through the formula-level entry point used by the proof search.
func TestApplySubstitutionOnFormulaReplacesEveryOccurrence(t *testing.T) {
	AST.Init()
	Core.InitDebugger()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a := fn("a")

	// The shape that broke SYN361+1.
	form := pred("q", fn("sk", x, x, fn("h")), x)
	got := Core.ApplySubstitutionsOnFormula(substOf(x, a), form)
	want := pred("q", fn("sk", a, a, fn("h")), a)

	if !got.Equals(want) {
		t.Fatalf("q(sk(X,X,h),X) with X |-> a: got %v", got.ToString())
	}
}

// And through the term-level entry point.
func TestApplySubstitutionOnTermReplacesEveryOccurrence(t *testing.T) {
	AST.Init()
	Core.InitDebugger()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a := fn("a")

	got := Core.ApplySubstitutionsOnTerm(substOf(x, a), fn("sk", x, x))
	want := fn("sk", a, a)

	if !got.Equals(want) {
		t.Fatalf("sk(X,X) with X |-> a: got %v", got.ToString())
	}
}

// A metavariable that is not the one being substituted must be left alone.
func TestSubstitutionLeavesOtherMetasAlone(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	a := fn("a")

	got := fn("sk", x, y, x).ReplaceAllSubTerm(x, a)
	want := fn("sk", a, y, a)

	if !got.Equals(want) {
		t.Fatalf("sk(X,Y,X) with X |-> a: got %v", got.ToString())
	}
}
