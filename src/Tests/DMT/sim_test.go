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

/**
 * This file tests the base functionnalities of DMT plugin :
 *	- Axioms of format : forall x.P(x)
 *	- Checks if it doesn't break the proof
 **/

package dmt_test

import (
	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"testing"

	"github.com/GoelandProver/Goeland/Mods/dmt"
)

/**
 * This function tests that forall x.P(x) is not registered as a rewrite rule
 **/
func TestAxiomRewriting(t *testing.T) {
	initDMT()

	// forall x.P(x)
	axiom := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", axiom.ToString())
	}
}

/**
 * This function tests that forall x.¬P(x) is not registered as a rewrite rule
 **/
func TestAxiomRewriting2(t *testing.T) {
	initDMT()

	// forall x.¬P(x)
	axiom := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", axiom.ToString())
	}
}

/**
 * This function tests that forall x.P(x, x) is not registered as a rewrite rule
 **/
func TestAxiomRewriting3(t *testing.T) {
	initDMT()

	// forall x.P(x)
	axiom := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", axiom.ToString())
	}
}

/**
 * This function tests if : forall x.x = x & forall x.x != x
 **/
func TestAxiomRewriting4(t *testing.T) {
	initDMT()

	// forall x.x = x
	axiom := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it's an equality.", axiom.ToString())
	}

	// forall x.x != x
	axiom = AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it's an equality.", axiom.ToString())
	}

	// forall x.¬(x = x)
	axiom = AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar()))))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it's an equality.", axiom.ToString())
	}

	// forall x.¬(x != x)
	axiom = AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar()))))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it's an equality.", axiom.ToString())
	}
}
