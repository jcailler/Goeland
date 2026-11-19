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

package tests_unif

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Unif"
)

func init() {
	Unif.InitDebugger()
}

func fn(name string, args ...AST.Term) AST.Term {
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.MkListV(args...))
}

func TestSetOverwritesExistingKey(t *testing.T) {
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a, b := fn("a"), fn("b")

	s := Unif.MakeEmptySubstitution()
	s.Set(x, a)
	s.Set(x, b)

	if v, _ := s.Get(x); v == nil || !v.Equals(b) {
		t.Fatalf("Set(X, b) after Set(X, a) gives %s", s.ToString())
	}
}

func TestMergeConflictingSubstitutionsFails(t *testing.T) {
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	a, b := fn("a"), fn("b")

	s1 := Unif.MakeEmptySubstitution()
	s1.Set(x, a)
	s2 := Unif.MakeEmptySubstitution()
	s2.Set(x, b)

	if merged, _ := Unif.MergeSubstitutions(s1, s2); !merged.Equals(Unif.Failure()) {
		t.Fatalf("merge({X |-> a}, {X |-> b}) gives %s", merged.ToString())
	}
}

// The unification BSE performs on MGT038+1: T occurs in the Skolem term.
func TestUnifyAgainstSkolemContainingTheMeta(t *testing.T) {
	s := AST.MakerMeta("S", 22, AST.TIndividual())
	to := AST.MakerMeta("TO", 38, AST.TIndividual())

	l := fn("cardinality_at_time", s, fn("skolem@T220", s, to))
	r := fn("cardinality_at_time", fn("first_movers"), to)

	if res := Unif.AddUnification(l, r, Unif.MakeEmptySubstitution()); !res.Equals(Unif.Failure()) {
		t.Fatalf("an occur-check violation unifies as %s", res.ToString())
	}
}

func TestUnifyReturnsTheActualBindings(t *testing.T) {
	s := AST.MakerMeta("S", 22, AST.TIndividual())
	to := AST.MakerMeta("TO", 38, AST.TIndividual())
	fm, c := fn("first_movers"), fn("c")

	res := Unif.AddUnification(fn("cardinality_at_time", s, c), fn("cardinality_at_time", fm, to), Unif.MakeEmptySubstitution())

	vs, _ := res.Get(s)
	vt, _ := res.Get(to)
	if vs == nil || !vs.Equals(fm) || vt == nil || !vt.Equals(c) {
		t.Fatalf("expected {S |-> first_movers, TO |-> c}, got %s", res.ToString())
	}
}

// A failed merge must stay a failure when an unbound key follows the conflict.
func TestMergeConflictingSubstitutionFollowedByFreshKeyFails(t *testing.T) {
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	z := AST.MakerMeta("Z", 2, AST.TIndividual())
	a, b, d := fn("a"), fn("b"), fn("d")

	s1 := Unif.MakeEmptySubstitution()
	s1.Set(x, a)

	s2 := Unif.MakeEmptySubstitution()
	s2.Set(x, b)
	s2.Set(z, d)

	merged, _ := Unif.MergeSubstitutions(s1, s2)
	if !merged.Equals(Unif.Failure()) {
		t.Fatalf("merge({X |-> a}, {X |-> b, Z |-> d}) gives %s", merged.ToString())
	}
}
