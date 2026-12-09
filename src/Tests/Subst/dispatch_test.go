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

func init() {
	Core.InitDebugger()
	Unif.InitDebugger()
}

func mixed(bindings ...[2]any) Lib.List[Unif.MixedSubstitution] {
	res := Lib.NewList[Unif.MixedSubstitution]()
	for _, b := range bindings {
		res.Append(Unif.MkMixedFromSubst(
			Unif.MakeSubstitution(b[0].(AST.Meta), b[1].(AST.Term)),
		))
	}
	return res
}

func bound(t *testing.T, subs Lib.List[Unif.MixedSubstitution], m AST.Meta) (AST.Term, bool) {
	t.Helper()
	for _, s := range subs.GetSlice() {
		switch single := s.Substitution().(type) {
		case Lib.Some[Unif.Substitution]:
			k, v := single.Val.Get()
			if k.Equals(m) {
				return v, true
			}
		}
	}
	return nil, false
}

// A binding of a mother meta reaches the father, which needs it to see two children disagree.
func TestMotherMetaBoundToATermIsKept(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(x)

	kept := Core.RemoveElementWithoutMM(mixed([2]any{x, fn("a")}), mm)
	if v, ok := bound(t, kept, x); !ok || !v.Equals(fn("a")) {
		t.Fatalf("X |-> a must be reported to the father, got %v", kept.Len())
	}
}

// Same when the mother meta is bound to a local meta rather than to a term.
func TestMotherMetaBoundToALocalMetaIsKept(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(x)

	kept := Core.RemoveElementWithoutMM(mixed([2]any{x, y}), mm)
	if kept.Empty() {
		t.Fatal("X |-> Y was dropped: the father never learns X is constrained")
	}
}

// The constraint travels along X |-> Y, Y |-> Z, Z |-> a, the chain that made NLP002+1 provable.
func TestConstraintTravelsThroughMetaChain(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())
	z := AST.MakerMeta("Z", 3, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(x)

	kept := Core.RemoveElementWithoutMM(
		mixed([2]any{x, y}, [2]any{y, z}, [2]any{z, fn("a")}),
		mm,
	)

	if _, ok := bound(t, kept, z); !ok {
		t.Fatalf("Z |-> a must be reported: X is transitively bound to a, got %d bindings", kept.Len())
	}
}

// A binding the father does not need is still dropped.
func TestUnrelatedBindingIsDropped(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	w := AST.MakerMeta("W", 4, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(x)

	kept := Core.RemoveElementWithoutMM(mixed([2]any{w, fn("a")}), mm)
	if !kept.Empty() {
		t.Fatalf("W |-> a does not concern the father and must be dropped, got %d", kept.Len())
	}
}

// The metavariables of a substitution's value count at any depth, X in s(s(X)) too.
func TestMetaNestedInAValueIsCollected(t *testing.T) {
	AST.Init()

	x := AST.MakerMeta("X", 1, AST.TIndividual())
	y := AST.MakerMeta("Y", 2, AST.TIndividual())

	metas := Core.GetMetaFromSubst(mixed([2]any{y, fn("s", fn("s", x))}))
	if !metas.Contains(x) {
		t.Fatal("X, nested in s(s(X)), is missing from the substitution's metavariables")
	}
	if !metas.Contains(y) {
		t.Fatal("the key Y is missing from the substitution's metavariables")
	}
}

// Closings that differ only on a leaf's meta share their cleared part, and each stays paired with its full closing (KRS202+1).
func TestClearedAndFullClosingsStayAligned(t *testing.T) {
	AST.Init()

	c := AST.MakerMeta("C", 1, AST.TIndividual())
	i := AST.MakerMeta("I", 2, AST.TIndividual())
	mm := Lib.EmptySet[AST.Meta]().Add(c)

	cleared, full, _ := Core.DispatchSubst(Lib.MkListV(
		mixed([2]any{i, fn("i1")}, [2]any{c, fn("a")}),
		mixed([2]any{i, fn("i2")}, [2]any{c, fn("a")}),
		mixed([2]any{i, fn("i3")}, [2]any{c, fn("b")}),
	), mm)

	if cleared.Len() != full.Len() {
		t.Fatalf("%d cleared closings for %d full ones", cleared.Len(), full.Len())
	}
	for k := range cleared.GetSlice() {
		key, _ := bound(t, cleared.At(k), c)
		value, _ := bound(t, full.At(k), c)
		if !key.Equals(value) {
			t.Fatalf("closing %d binds C to %s in its key and to %s in full", k, key.ToString(), value.ToString())
		}
	}
}
