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
	"strings"
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Core"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Unif"
)

// A node knows Y and W from its mother and introduced X, which nothing it sends up mentions.
func hiddenMetaUnifiers() (Core.Unifier, Core.Unifier, AST.Meta, Lib.Set[AST.Meta]) {
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	w := AST.MakerMeta("W", 3, AST.TIndividual())

	node, sibling := Core.MakeUnifier(), Core.MakeUnifier()
	for _, s := range []Lib.List[Unif.MixedSubstitution]{
		mixed([2]any{y, fn("c")}, [2]any{x, fn("a")}),
		mixed([2]any{y, fn("c")}, [2]any{x, fn("b")}),
	} {
		node.AddSubstitutions(s, s)
	}
	for _, s := range []Lib.List[Unif.MixedSubstitution]{
		mixed([2]any{w, fn("d")}),
		mixed([2]any{w, fn("e")}),
	} {
		sibling.AddSubstitutions(s, s)
	}
	return node, sibling, x, Lib.EmptySet[AST.Meta]().Add(y).Add(w)
}

// The father's merge drops X from the node's keys, so its two closings count once in the product.
func TestFatherMergeDropsANodesHiddenMeta(t *testing.T) {
	AST.Init()
	Glob.SetProof(true)
	defer Glob.SetProof(false)

	node, sibling, x, known := hiddenMetaUnifiers()
	merged := Core.MergeUnifierList([]Core.Unifier{node, sibling}, known)

	if n := strings.Count(merged.ToString(), "-->"); n != 2 {
		t.Fatalf("%d groups after the merge, 2 expected: X should have left the node's keys", n)
	}
	if _, ok := bound(t, merged.GetUnifier(), x); !ok {
		t.Fatalf("X lost the value the proof reads")
	}
}

// A leaf closes in three ways, X |-> Y, Y |-> a and Y |-> b, on metavariables of its mother, and keeps one group per closing.
func threeClosings() (Core.Unifier, AST.Meta, AST.Meta, Lib.Set[AST.Meta]) {
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(x).Add(y)

	u := Core.MakeUnifier()
	for _, s := range []Lib.List[Unif.MixedSubstitution]{
		mixed([2]any{x, y}),
		mixed([2]any{y, fn("a")}),
		mixed([2]any{y, fn("b")}),
	} {
		u.AddSubstitutions(s, s)
	}
	return u, x, y, mm
}

// The father picks Y |-> a, and X |-> Y, compatible with it but another closing, does not go up with it.
func TestOnlyThePickedClosingGoesUp(t *testing.T) {
	AST.Init()
	Glob.SetProof(true)
	defer Glob.SetProof(false)

	u, x, y, mm := threeClosings()
	u.KeepClosingsOf(mixed([2]any{y, fn("a")}), mm)

	got := u.GetUnifier()
	if v, ok := bound(t, got, y); !ok || !v.Equals(fn("a")) {
		t.Fatalf("the picked closing Y |-> a is not the unifier sent up")
	}
	if _, ok := bound(t, got, x); ok {
		t.Fatalf("X is bound although the picked closing leaves it free")
	}
}

// After a backtrack the father picks Y |-> b, which the first pick must not have dropped from the node's unifier.
func TestAnotherPickFindsItsClosing(t *testing.T) {
	AST.Init()
	Glob.SetProof(true)
	defer Glob.SetProof(false)

	full, _, y, mm := threeClosings()

	first := full.Copy()
	first.KeepClosingsOf(mixed([2]any{y, fn("a")}), mm)

	second := full.Copy()
	second.KeepClosingsOf(mixed([2]any{y, fn("b")}), mm)
	if v, ok := bound(t, second.GetUnifier(), y); !ok || !v.Equals(fn("b")) {
		t.Fatalf("the second pick Y |-> b lost its closing")
	}
}

// Without an exact match the compatible groups are kept, as before.
func TestNoExactClosingFallsBackOnCompatibleOnes(t *testing.T) {
	AST.Init()
	Glob.SetProof(true)
	defer Glob.SetProof(false)

	u, x, y, mm := threeClosings()
	u.KeepClosingsOf(mixed([2]any{y, fn("c")}), mm)

	if u.IsEmpty() {
		t.Fatal("no group kept, the compatible closing X |-> Y was dropped")
	}
	if v, ok := bound(t, u.GetUnifier(), x); !ok || !v.Equals(y) {
		t.Fatalf("the compatible closing X |-> Y should be the one left")
	}
}

// X is reachable from Y in what the node sends up, so it stays in the father's keys and the pick X |-> b finds its closing.
func TestFatherMergeKeepsAMetaThatGoesUp(t *testing.T) {
	AST.Init()
	Glob.SetProof(true)
	defer Glob.SetProof(false)

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	fx := AST.MakerFun(AST.MakerId("f"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x))
	mm := Lib.EmptySet[AST.Meta]().Add(y)

	sa := mixed([2]any{y, fx}, [2]any{x, fn("a")})
	sb := mixed([2]any{y, fx}, [2]any{x, fn("b")})
	node, sibling := Core.MakeUnifier(), Core.MakeUnifier()
	node.AddSubstitutions(sa, sa)
	node.AddSubstitutions(sb, sb)
	empty := Lib.NewList[Unif.MixedSubstitution]()
	sibling.AddSubstitutions(empty, empty)

	known := mm.Union(Core.GetMetaFromSubst(sa)).Union(Core.GetMetaFromSubst(sb))
	father := Core.MergeUnifierList([]Core.Unifier{node, sibling}, known)
	father.KeepClosingsOf(sb, mm)

	if v, ok := bound(t, father.GetUnifier(), x); !ok || !v.Equals(fn("b")) {
		t.Fatalf("the pick X |-> b is not the unifier sent up")
	}
}
