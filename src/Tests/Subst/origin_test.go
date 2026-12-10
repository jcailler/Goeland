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
)

// A term produced by a substitution remembers the metavariable it replaced.
func TestSubstitutedTermRemembersItsMeta(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a := fn("a")

	got := x.ReplaceAllSubTerm(x, a)
	if !got.Equals(a) {
		t.Fatalf("the term must read as the substituted one, got %v", got.ToString())
	}
	if !AST.Origin(got).Equals(x) {
		t.Fatalf("Origin should give X back, got %v", AST.Origin(got).ToString())
	}
}

// A term that replaced nothing is its own origin.
func TestUntouchedTermIsItsOwnOrigin(t *testing.T) {
	AST.Init()
	a := fn("a")
	if !AST.Origin(a).Equals(a) {
		t.Fatal("a term that replaced nothing is its own origin")
	}
}

// X |-> Y then Y |-> a still points back at X.
func TestOriginFollowsComposition(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	a := fn("a")

	viaA := x.ReplaceAllSubTerm(x, y).ReplaceAllSubTerm(y, a)
	if !viaA.Equals(a) {
		t.Fatalf("expected a, got %v", viaA.ToString())
	}
	if !AST.Origin(viaA).Equals(x) {
		t.Fatalf("Origin should follow back to X, got %v", AST.Origin(viaA).ToString())
	}
}

// The origin survives Copy and a substitution inside the term's arguments.
func TestOriginSurvivesCopyAndRebuild(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())

	got := x.ReplaceAllSubTerm(x, fn("sk", y))
	if !AST.Origin(got.Copy()).Equals(x) {
		t.Fatal("Copy must carry the origin over")
	}
	if !AST.Origin(got.ReplaceAllSubTerm(y, fn("a"))).Equals(x) {
		t.Fatal("substituting inside the arguments must keep the origin")
	}
}

// The same holds through the formula-level substitution the search uses.
func TestOriginThroughFormulaSubstitution(t *testing.T) {
	AST.Init()
	Core.InitDebugger()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a := fn("a")

	res := Core.ApplySubstitutionsOnFormula(substOf(x, a), pred("p", x))
	arg := res.(AST.Pred).GetArgs().At(0)
	if !arg.Equals(a) {
		t.Fatalf("the formula must read p(a), got %v", res.ToString())
	}
	if !AST.Origin(arg).Equals(x) {
		t.Fatalf("Origin of the argument should be X, got %v", AST.Origin(arg).ToString())
	}
}

// DeepOrigin also rewrites the arguments: f(a, b), built from f(X, Y), gives f(X, Y) back.
func TestDeepOriginRewritesTheArguments(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())

	got := fn("f", x, y).ReplaceAllSubTerm(x, fn("a")).ReplaceAllSubTerm(y, fn("b"))
	if !got.Equals(fn("f", fn("a"), fn("b"))) {
		t.Fatalf("the term must read f(a, b), got %v", got.ToString())
	}
	if !AST.DeepOrigin(got).Equals(fn("f", x, y)) {
		t.Fatalf("DeepOrigin should give f(X, Y) back, got %v", AST.DeepOrigin(got).ToString())
	}
}
