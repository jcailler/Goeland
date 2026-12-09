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

func init() {
	Unif.InitDebugger()
}

func pair(name string, l, r AST.Term) AST.Term {
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.MkListV(l, r))
}

// Under X |-> Y, f(X, Y) and f(b, d) do not unify: that would need b = d.
func TestUnificationFollowsABindingToAMetavariable(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())
	y := AST.MakerMeta("Y", -1, AST.TIndividual())

	subst := Unif.MakeEmptySubstitution()
	subst.Set(x, y)
	res := Unif.AddUnification(pair("f", x, y), pair("f", fn("b"), fn("d")), subst)
	if !res.Equals(Unif.Failure()) {
		t.Fatalf("f(X, Y) and f(b, d) unify under X |-> Y as %s, want a failure", res.ToString())
	}
}

// The same with the shape of SET983+1.
func TestUnificationKeepsEarlierConstraints(t *testing.T) {
	AST.Init()
	i := AST.TIndividual()
	a34, b36 := AST.MakerMeta("A34", -1, i), AST.MakerMeta("B36", -1, i)
	c38, d40 := AST.MakerMeta("C38", -1, i), AST.MakerMeta("D40", -1, i)

	subst := Unif.MakeEmptySubstitution()
	subst.Set(a34, b36)
	subst.Set(c38, d40)
	l := pair("cp", pair("si", a34, b36), pair("si", c38, d40))
	r := pair("cp", pair("si", fn("b"), fn("d")), pair("si", fn("c"), fn("e")))
	if res := Unif.AddUnification(l, r, subst); !res.Equals(Unif.Failure()) {
		t.Fatalf("unified as %s although A34 = B36 needs b = d", res.ToString())
	}
}

// When the bindings agree, the unification still succeeds and honours them.
func TestUnificationThroughABindingStillSucceeds(t *testing.T) {
	AST.Init()
	x := AST.MakerMeta("X", -1, AST.TIndividual())
	y := AST.MakerMeta("Y", -1, AST.TIndividual())

	subst := Unif.MakeEmptySubstitution()
	subst.Set(x, y)
	res := Unif.AddUnification(pair("f", x, y), pair("f", fn("b"), fn("b")), subst)
	if res.Equals(Unif.Failure()) {
		t.Fatal("f(X, Y) and f(b, b) do not unify under X |-> Y")
	}
	for _, m := range []AST.Meta{x, y} {
		if v, _ := res.Get(m); v == nil || !v.Equals(fn("b")) {
			t.Fatalf("%s is not bound to b in %s", m.ToString(), res.ToString())
		}
	}
}
