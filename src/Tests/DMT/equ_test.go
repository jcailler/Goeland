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
 *	- equivalence-only initialisation
 *	- feeding of equivalence axioms in the code-tree and rewrite test
 *	- feeding of non-equivalence axioms in the code-tree
 *	- feeding multiple versions of the same atom
 *	- feeding multiple versions of the same atom with a constant
 **/

package dmt_test

import (
	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Core"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Search"
	typing "github.com/GoelandProver/Goeland/Typing"
	"github.com/GoelandProver/Goeland/Unif"
	"os"
	"testing"

	"github.com/GoelandProver/Goeland/Mods/dmt"
)

var a AST.Fun
var x AST.TypedVar
var y AST.TypedVar
var z AST.TypedVar
var P AST.Id
var Q AST.Id
var f AST.Id

// Init variables for test
func TestMain(m *testing.M) {
	// Same order as main: AST defines the native types that Typing registers.
	Glob.InitLogs()
	AST.InitDebugger()
	typing.InitDebugger()
	Unif.InitDebugger()
	dmt.InitDebugger()
	Core.InitDebugger()
	Search.InitDebugger()
	AST.Init()
	typing.Init()
	declareDMTSymbols()
	a = AST.MakerConst(AST.MakerId("a"))
	x = AST.MakerTypedVar("x", AST.TIndividual())
	y = AST.MakerTypedVar("y", AST.TIndividual())
	z = AST.MakerTypedVar("z", AST.TIndividual())
	P = AST.MakerId("P")
	Q = AST.MakerId("Q")
	f = AST.MakerId("f")
	os.Exit(m.Run())
}

// Makers a plugin manager and inits the DMT for equivalences tests
func initDMT() {
	dmt.InitPlugin()
}

/******************************************************************************
 * TEST AXIOM REGISTRATION
 ******************************************************************************/

/**
 * This function tests that equivalence axioms are registered in the rewrite tree.
 **/
func TestEquRegistration(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	// Something without forall should also be registered.

	// P(a) <=> forall y.Q(a, y)
	equPred2 := AST.MakerEqu(
		AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)),
		AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))),
	)

	if !dmt.RegisterAxiom(equPred2) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred2.ToString())
	}

	// If the two formulas are atomic, it shouldn't be registered

	// forall x.P(x) <=> Q(x, a)
	equPred3 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), a)),
		),
	)

	if dmt.RegisterAxiom(equPred3) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (the two formulas are atomic).", equPred3.ToString())
	}

	// The right-side is atomic, and not the left !

	// forall x.(P(x) => Q(x, a)) <=> Q(a, x)
	equPred4 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerImp(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), a))),
			AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, x.ToBoundVar())),
		),
	)

	if !dmt.RegisterAxiom(equPred4) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred4.ToString())
	}

	// Inside forall

	// forall x.(forall y.Q(x, y)) <=> P(x)
	equPred5 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
		),
	)

	if !dmt.RegisterAxiom(equPred5) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred5.ToString())
	}

	// Outside forall

	// forall x.forall y.Q(x, y) <=> P(x)
	equPred6 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerAll(
			Lib.MkListV[AST.TypedVar](y),
			AST.MakerEqu(
				AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())),
				AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			),
		),
	)

	if dmt.RegisterAxiom(equPred6) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", equPred6.ToString())
	}

	// Negative atom

	// forall x.¬P(x) <=> forall y.Q(x, y)
	equPred7 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred7) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred7.ToString())
	}

	// Negative atom & negative equivalence

	// forall x.¬P(x) <=> ¬forall y.Q(x, y)
	equPred8 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())))),
		),
	)

	if !dmt.RegisterAxiom(equPred8) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred8.ToString())
	}

	// (x = x) => forall x. P(x) shouldn't be registered (because equality and dmt are managed separately)
	neqPred := AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar()))
	eqPred9 := AST.MakerEqu(
		neqPred,
		AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
	)
	if dmt.RegisterAxiom(eqPred9) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (equalities are not registered).", eqPred9.ToString())
	}

	// (Vx (x = x)) => forall x. P(x) shouldn't be registered
	neqPred2 := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))
	eqPred10 := AST.MakerEqu(
		neqPred2,
		AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
	)
	if dmt.RegisterAxiom(eqPred10) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (equalities are not registered).", eqPred10.ToString())
	}

	// forall x.¬(x = x) <=> forall y. Q(x, y) shouldn't be registered
	eqPred11 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar()))),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)
	if dmt.RegisterAxiom(eqPred11) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (equalities are not registered).", eqPred11.ToString())
	}

	// forall x, y. P(x) <=> forall z. Q(y, z): y is not bound by P(x)
	equPred12 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x, y),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](z), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), z.ToBoundVar()))),
		),
	)
	if dmt.RegisterAxiom(equPred12) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", equPred12.ToString())
	}

}

/**
 * This function tests that simple axioms are registered in the rewrite tree.
 **/
func TestSimpleAxiomRegistration(t *testing.T) {
	initDMT()
	// forall x.P(x)
	simplePred := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())))

	if dmt.RegisterAxiom(simplePred) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", simplePred.ToString())
	}

	// If it's a fact, it shouldn't be registered

	// P(a)
	simplePred2 := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))

	if dmt.RegisterAxiom(simplePred2) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (a fact has to be kept).", simplePred2.ToString())
	}

	// forall x.¬P(x)
	simplePred3 := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))))

	if dmt.RegisterAxiom(simplePred3) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", simplePred3.ToString())
	}

	// a = b shouldn't be registered (because equality and dmt are managed separately)
	eqPred := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))

	if dmt.RegisterAxiom(eqPred) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (equalities are not registered).", eqPred.ToString())
	}

	// a != b shouldn't be registered (because equality and dmt are managed separately)
	neqPred := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))

	if dmt.RegisterAxiom(neqPred) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't (equalities are not registered).", neqPred.ToString())
	}
}

/**
 * This function tests that => axioms are registered in the rewrite tree.
 **/
func TestImpRegistration(t *testing.T) {
	initDMT()
	// forall x.P(x) => forall y.Q(x, y)
	impPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerImp(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if dmt.RegisterAxiom(impPred) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when polarization isn't activated.", impPred.ToString())
	}
}

/******************************************************************************
 * TEST REWRITING
 ******************************************************************************/

/**
 * This function tests a simple rewrite with equivalence
 **/
func TestEquRewrite1(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar())))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * This function tests a negative rewrite with equivalence
 **/
func TestEquRewrite2(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Insertion of a negative atom
 **/
func TestEquRewrite3(t *testing.T) {
	initDMT()
	// forall x.¬P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Insertion of a negative atom
 **/
func TestEquRewrite4(t *testing.T) {
	initDMT()
	// forall x.¬P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar())))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Insertion of a negative atom with negative equivalence
 **/
func TestEquRewrite5(t *testing.T) {
	initDMT()
	// forall x.¬P(x) <=> ¬forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerNot(AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar())))))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Insertion of a negative atom with negative equivalence
 **/
func TestEquRewrite6(t *testing.T) {
	initDMT()
	// forall x.¬P(x) <=> ¬forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar()))),
			AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !forms.At(0).Equals(AST.MakerNot(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))))) ||
		subst.Len() > 0 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Test subst
 **/
func TestSubst1(t *testing.T) {
	initDMT()
	Glob.EnableDebug()
	// forall x.P(x, x) <=> P(x, x) ^ Q(x, x)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())),
			AST.MakerAnd(Lib.MkListV[AST.Form](AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), x.ToBoundVar())))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	Y := AST.MakerMeta("Y", 1, AST.TIndividual())
	Z := AST.MakerMeta("Z", 1, AST.TIndividual())

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](Y, Z))

	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	if !(forms.At(0).Equals(AST.MakerAnd(Lib.MkListV[AST.Form](AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](Y, Y)), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](Y, Y))))) ||
		forms.At(0).Equals(AST.MakerAnd(Lib.MkListV[AST.Form](AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](Z, Z)), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](Z, Z)))))) ||
		subst.Len() != 1 {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

/**
 * Test subst
 **/
func TestSubst2(t *testing.T) {
	initDMT()
	// P(a) <=> forall y.Q(a, y)
	equPred := AST.MakerEqu(
		AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)),
		AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	X := AST.MakerMeta("X", 1, AST.TIndividual())

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](X))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) > 1 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := substs[0].GetSaf().GetForm()
	subst := substs[0].GetSaf().GetSubst()

	if forms.Len() > 1 {
		t.Fatalf("Error: %s can be rewritten by more than one formula when it should be rewritten by only one.", form.ToString())
	}

	// The substitution is a list of MixedSubstitution now: look X up in it.
	var Y AST.Term
	for _, ms := range subst.GetSlice() {
		switch sub := ms.Substitution().(type) {
		case Lib.Some[Unif.Substitution]:
			if k, v := sub.Val.Get(); k.Equals(X) {
				Y = v
			}
		}
	}

	if !forms.At(0).Equals(AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar())))) ||
		!(subst.Len() == 1 && Y.Equals(a)) {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.At(0).ToString())
	}
}

func TestSubst3(t *testing.T) {
	initDMT()
	axiom := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x, y),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), AST.MakerFun(f, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar())))),
			AST.MakerAnd(Lib.MkListV[AST.Form](AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())))),
		),
	)

	if !dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", axiom.ToString())
	}

	X := AST.MakerMeta("X2", 1, AST.TIndividual())
	Y := AST.MakerMeta("Y2", 1, AST.TIndividual())

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](X, Y))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) != 1 && !isRewriteFailure(substs[0].GetSaf().GetSubst()) {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s - %v.", form.ToString(), substs[0].GetSaf().GetForm().At(0).ToString(), substs[0].GetSaf().GetSubst().ToString(Unif.MixedSubstitution.ToString, ", ", "{}"))
	}
}

/******************************************************************************
 * TEST MULTIPLE VERSIONS OF ONE AXIOM
 ******************************************************************************/

func TestMultipleAxiomDefinition(t *testing.T) {
	initDMT()
	// P(a) <=> forall y.Q(a, y)
	equPred := AST.MakerEqu(
		AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)),
		AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))),
	)
	// P(a) <=> forall y.Q(y, a)
	equPred2 := AST.MakerEqu(
		AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a)),
		AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), a))),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}
	if !dmt.RegisterAxiom(equPred2) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred2.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) != 2 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	// The substitution comes back beside the formulas: apply it before comparing.
	forms := instantiated(substs[0])
	forms.Append(instantiated(substs[1]).GetSlice()...)

	if forms.Len() != 2 {
		t.Fatalf("Error: %s can be rewritten by more than two formulas when it should be rewritten by only two.", form.ToString())
	}

	if !Lib.ListMem[AST.Form](AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))), forms) ||
		!Lib.ListMem[AST.Form](AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), a))), forms) {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.ToString(AST.Form.ToString, ", ", "[]"))
	}

	// Each rewriting names the axiom it comes from.
	for _, s := range substs {
		axiom := dmt.GetRegisteredAxioms().At(s.GetId_rewrite()).(AST.Equ)
		if !axiom.GetF2().Equals(s.GetSaf().GetForm().At(0)) {
			t.Fatalf("Error: %s was rewritten into %s by %s.", form.ToString(), s.GetSaf().GetForm().At(0).ToString(), axiom.ToString())
		}
	}
}

func TestMultipleAxiomDefinition2(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)
	// P(a) <=> forall y.Q(y, a)
	equPred2 := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), x.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}
	if !dmt.RegisterAxiom(equPred2) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred2.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) != 2 {
		t.Fatalf("Error: more than one rewrite rule found for %s when it should have only one.", form.ToString())
	}

	forms := instantiated(substs[0])
	forms.Append(instantiated(substs[1]).GetSlice()...)

	if forms.Len() != 2 {
		t.Fatalf("Error: %s can be rewritten by more than two formulas when it should be rewritten by only two.", form.ToString())
	}

	if !Lib.ListMem[AST.Form](AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar()))), forms) ||
		!Lib.ListMem[AST.Form](AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), a))), forms) {
		t.Fatalf("Error: %s has not been rewritten as expected. Actual: %s.", form.ToString(), forms.ToString(AST.Form.ToString, ", ", "[]"))
	}
}

// $true and $false are never a rule's head, but may be its consequent.
func TestTopIsNoHead(t *testing.T) {
	initDMT()
	top := AST.MakerTop()
	pa := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))

	// $true <=> forall y. Q(y, y)
	topDef := AST.MakerEqu(top, AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar(), y.ToBoundVar()))))
	if dmt.RegisterAxiom(topDef) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", topDef.ToString())
	}

	// $true <=> P(a)
	pDef := AST.MakerEqu(top, pa)
	if !dmt.RegisterAxiom(pDef) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", pDef.ToString())
	}

	substs, err := dmt.Rewrite(pa)
	if err != nil || len(substs) != 1 || !Lib.ListMem[AST.Form](top, substs[0].GetSaf().GetForm()) {
		t.Fatalf("Error: %s has not been rewritten into %s.", pa.ToString(), top.ToString())
	}
}

// A rewriting must not change the rule: the second atom gets its own metavariables.
func TestRewriteTwice(t *testing.T) {
	initDMT()
	// forall x, y. (P(x) & ~P(y)) <=> Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x, y),
		AST.MakerEqu(
			AST.MakerAnd(Lib.MkListV[AST.Form](
				AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
				AST.MakerNot(AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y.ToBoundVar()))),
			)),
			AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar())),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	for i := 0; i < 2; i++ {
		X := AST.MakerMeta("X", 1, AST.TIndividual())
		Y := AST.MakerMeta("Y", 1, AST.TIndividual())
		form := AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](X, Y))
		substs, err := dmt.Rewrite(form)

		if err != nil || len(substs) != 1 {
			t.Fatalf("Error: %s has not been rewritten once.", form.ToString())
		}

		metas := substs[0].GetSaf().GetForm().At(0).GetMetas()
		if metas.Cardinal() != 2 || !metas.Contains(X) || !metas.Contains(Y) {
			t.Fatalf("Error: rewriting %s #%d gave %s.", form.ToString(), i, metas.Elements().ToString(AST.Meta.ToString, ", ", "{}"))
		}
	}
}

// Only a rewriting step names the axiom it rewrites with.
func TestRewrittenWithOnlyOnRewrite(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)
	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	if _, isSome := (Search.TableauxProof{Search.ProofStruct{Rule: "GAMMA_FORALL"}}).RewrittenWith().(Lib.Some[AST.Form]); isSome {
		t.Fatalf("Error: a gamma step names an axiom it rewrites with.")
	}
	if _, isSome := (Search.TableauxProof{Search.ProofStruct{Rule: "Rewrite"}}).RewrittenWith().(Lib.Some[AST.Form]); !isSome {
		t.Fatalf("Error: a rewriting step names no axiom.")
	}
}

// The DMT does not type its axioms, so P(_V0) on $i and on color print alike but keep their own consequents.
func TestSameRankOtherType(t *testing.T) {
	initDMT()
	color := AST.MkTyConst("color")
	typing.AddToGlobalEnv("color", AST.TType())
	typing.AddToGlobalEnv("R", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(color)), AST.TProp()))
	R := AST.MakerId("R")
	z := AST.MakerTypedVar("z", color)

	// forall x.P(x) <=> forall y.Q(x, y)
	iDef := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)
	// forall z:color. P(z) <=> (R(z) & R(z))
	colorDef := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](z),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z.ToBoundVar())),
			AST.MakerAnd(Lib.MkListV[AST.Form](
				AST.MakerPred(R, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z.ToBoundVar())),
				AST.MakerPred(R, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z.ToBoundVar())),
			)),
		),
	)
	for _, axiom := range []AST.Form{iDef, colorDef} {
		if !dmt.RegisterAxiom(axiom) {
			t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", axiom.ToString())
		}
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)
	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}
	for _, s := range substs {
		if rewritten := instantiated(s).At(0); !rewritten.GetMetas().IsEmpty() {
			t.Fatalf("Error: %s was rewritten into %s, which holds a metavariable of another rule.", form.ToString(), rewritten.ToString())
		}
	}
}

// A rule's metavariable only stands for the atom's term, so the rewritten formula reads as the atom was built.
func TestRewrittenFormulaReadsAsBuilt(t *testing.T) {
	initDMT()
	// forall x.P(x) <=> forall y.Q(x, y)
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)
	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)
	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	built := AST.DeepOriginForm(substs[0].GetSaf().GetForm().At(0))
	want := AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y.ToBoundVar())))
	if !built.Equals(want) {
		t.Fatalf("Error: the rewritten formula reads %s as it was built, want %s.", built.ToString(), want.ToString())
	}
}

/**
 * This function tests the error that should be returned if something is not in the rewrite tree
 **/
func TestError(t *testing.T) {
	initDMT()
	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s found in rewrite tree when it's empty.", form.ToString())
	}

	if len(substs) > 1 || !isRewriteFailure(substs[0].GetSaf().GetSubst()) {
		t.Fatalf("Error: error not triggered when searching for something not in the rewrite tree.")
	}
}

/**
 * Sorting test : top/bot formulas should be first in line
 **/
func TestSort(t *testing.T) {
	initDMT()
	equPred := AST.MakerAll(
		Lib.MkListV[AST.TypedVar](x),
		AST.MakerEqu(
			AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())),
			AST.MakerAll(Lib.MkListV[AST.TypedVar](y), AST.MakerPred(Q, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar(), y.ToBoundVar()))),
		),
	)

	if !dmt.RegisterAxiom(equPred) {
		t.Fatalf("Error: %s hasn't been registered as a rewrite rule.", equPred.ToString())
	}

	axiom := AST.MakerAll(Lib.MkListV[AST.TypedVar](x), AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x.ToBoundVar())))

	if dmt.RegisterAxiom(axiom) {
		t.Fatalf("Error: %s has been registered as a rewrite rule when it shouldn't.", axiom.ToString())
	}

	// forall x.P(x) and forall x.P(x) <=> forall y.Q(x, y) are in the rewrite tree.

	form := AST.MakerPred(P, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	substs, err := dmt.Rewrite(form)

	if err != nil {
		t.Fatalf("Error: %s not found in the rewrite tree when it should.", form.ToString())
	}

	if len(substs) != 1 {
		t.Fatal("Error: substs size should be 1.")
	}

	others := substs[0].GetSaf().GetForm()

	if others.Len() > 1 {
		t.Fatal("Error: rewritten formulas are not properly sorted (2).")
	}
}

/* Types the symbols the tests build by hand, as reading a problem would. */
func declareDMTSymbols() {
	i := AST.TIndividual()
	unary := AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i)), i)
	unaryProp := AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i)), AST.TProp())
	binaryProp := AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i, i)), AST.TProp())

	for _, name := range []string{"a", "b", "c", "d"} {
		typing.AddToGlobalEnv(name, i)
	}
	typing.AddToGlobalEnv("f", unary)
	typing.AddToGlobalEnv("g", unary)
	typing.AddToGlobalEnv("P", unaryProp)
	typing.AddToGlobalEnv("Q", binaryProp)
}

/* A rewrite that finds nothing comes back with the failure marker, not an empty substitution. */
func isRewriteFailure(s Lib.List[Unif.MixedSubstitution]) bool {
	return s.Len() == 1 && s.At(0).Equals(Unif.MkMixedFromSubst(Unif.Failure()[0]))
}

/* The formulas of a rewriting, read under the substitution it came with. */
func instantiated(isf Core.IntSubstAndForm) Lib.List[AST.Form] {
	saf := isf.GetSaf()
	res := Lib.NewList[AST.Form]()
	for _, f := range saf.GetForm().GetSlice() {
		res.Append(Core.ApplySubstitutionsOnFormula(saf.GetSubst(), f))
	}
	return res
}
