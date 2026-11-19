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
* This file tests the delta and gamma rules: skolemisation replaces an
* existential variable with a fresh function symbol, instantiation replaces a
* universal one with a fresh metavariable.
*
* It is the port of the untyped half of the old Search/search_test.go. The typed
* half tested the polymorphic type system that no longer exists, the way
* Tests/Typing's old tests did, and went with it.
**/

package tests_sko

import (
	"os"
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Core"
	"github.com/GoelandProver/Goeland/Lib"
	typing "github.com/GoelandProver/Goeland/Typing"
	"github.com/GoelandProver/Goeland/Unif"
)

func noTy() Lib.List[AST.Ty] { return Lib.NewList[AST.Ty]() }

func noMeta() Lib.Set[AST.Meta] { return Lib.EmptySet[AST.Meta]() }

func pred(name string, args ...AST.Term) AST.Form {
	return AST.MakerPred(AST.MakerId(name), noTy(), Lib.MkListV(args...))
}

func vars(v ...AST.TypedVar) Lib.List[AST.TypedVar] { return Lib.MkListV(v...) }

func newVar(name string) AST.TypedVar {
	return AST.MakerTypedVar(name, AST.TIndividual())
}

// asTerm turns a variable into the term the formula makers expect.
func asTerm(v AST.TypedVar) AST.Term { return AST.MakerVar(v.GetName()) }

func TestMain(m *testing.M) {
	// Same order as main: AST defines the TPTP native types, Typing registers
	// them. A term built before that panics on a nil type.
	AST.InitDebugger()
	typing.InitDebugger()
	Unif.InitDebugger()
	AST.Init()
	typing.Init()

	i := AST.TIndividual()
	typing.AddToGlobalEnv("P", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i)), AST.TProp()))
	typing.AddToGlobalEnv("R", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i, i)), AST.TProp()))

	os.Exit(m.Run())
}

/*** The delta rule ***/

func TestExistentialBecomesAFreshConstant(t *testing.T) {
	// exists x. P(x) -- x becomes a constant, that is a function with no argument
	x := newVar("x")
	form := AST.MakerEx(vars(x), pred("P", asTerm(x)))

	skolemized := Core.Skolemize(form, noMeta())

	p, ok := skolemized.(AST.Pred)
	if !ok {
		t.Fatalf("the existential survived skolemisation: %v", skolemized.ToString())
	}
	if p.GetArgs().Len() != 1 {
		t.Fatalf("wrong number of arguments after skolemisation: %v", p.ToString())
	}
	fun, ok := p.GetArgs().At(0).(AST.Fun)
	if !ok {
		t.Fatalf("skolemisation did not produce a function: %v", p.ToString())
	}
	if fun.GetArgs().Len() != 0 {
		t.Errorf("the symbol of a closed formula takes no argument, got %v", fun.ToString())
	}
}

func TestNegatedUniversalBecomesAFreshConstant(t *testing.T) {
	// not(forall x. P(x)) -- same as an existential, under the negation
	x := newVar("x")
	form := AST.MakerNot(AST.MakerAll(vars(x), pred("P", asTerm(x))))

	skolemized := Core.Skolemize(form, noMeta())

	neg, ok := skolemized.(AST.Not)
	if !ok {
		t.Fatalf("the negation was lost: %v", skolemized.ToString())
	}
	p, ok := neg.GetForm().(AST.Pred)
	if !ok {
		t.Fatalf("the universal survived skolemisation: %v", skolemized.ToString())
	}
	fun, ok := p.GetArgs().At(0).(AST.Fun)
	if !ok {
		t.Fatalf("skolemisation did not produce a function: %v", p.ToString())
	}
	if fun.GetArgs().Len() != 0 {
		t.Errorf("the symbol of a closed formula takes no argument, got %v", fun.ToString())
	}
}

/*
A Skolem symbol takes the branch's metavariables as arguments: the value it
stands for may depend on them. This is what keeps the symbol from being read as
a constant that existed before the branch.
*/
func TestSkolemSymbolTakesTheBranchMetas(t *testing.T) {
	x := newVar("x")
	form := AST.MakerEx(vars(x), pred("P", asTerm(x)))

	// Set.Add returns a new set, it does not modify the receiver.
	branchMetas := Lib.EmptySet[AST.Meta]().Add(AST.MakerMeta("X", 0, AST.TIndividual()))

	skolemized := Core.Skolemize(form, branchMetas)

	p, ok := skolemized.(AST.Pred)
	if !ok {
		t.Fatalf("the existential survived skolemisation: %v", skolemized.ToString())
	}
	fun, ok := p.GetArgs().At(0).(AST.Fun)
	if !ok {
		t.Fatalf("skolemisation did not produce a function: %v", p.ToString())
	}
	if fun.GetArgs().Len() != 1 {
		t.Fatalf("the branch's metavariable is not an argument of the symbol: %v", fun.ToString())
	}
	if _, ok := fun.GetArgs().At(0).(AST.Meta); !ok {
		t.Errorf("the symbol's argument is not a metavariable: %v", fun.ToString())
	}
}

/*** The gamma rule ***/

func TestUniversalBecomesAFreshMeta(t *testing.T) {
	// forall x. P(x) -- x becomes a metavariable
	x := newVar("x")
	form := Core.MakeFormAndTerm(AST.MakerAll(vars(x), pred("P", asTerm(x))), Lib.NewList[AST.Term]())

	instantiated, metas := Core.Instantiate(form, 0)

	if metas.Cardinal() != 1 {
		t.Fatalf("wrong number of metavariables: %v", metas.Cardinal())
	}
	p, ok := instantiated.GetForm().(AST.Pred)
	if !ok {
		t.Fatalf("the universal survived instantiation: %v", instantiated.GetForm().ToString())
	}
	meta, ok := p.GetArgs().At(0).(AST.Meta)
	if !ok {
		t.Fatalf("instantiation did not produce a metavariable: %v", p.ToString())
	}
	if !meta.Equals(metas.Elements().At(0)) {
		t.Errorf("the metavariable in the formula is not the one reported: %v vs %v",
			meta.ToString(), metas.Elements().At(0).ToString())
	}
}

func TestNegatedExistentialBecomesAFreshMeta(t *testing.T) {
	// not(exists x. P(x)) -- same as a universal, under the negation
	x := newVar("x")
	form := Core.MakeFormAndTerm(
		AST.MakerNot(AST.MakerEx(vars(x), pred("P", asTerm(x)))),
		Lib.NewList[AST.Term]())

	instantiated, metas := Core.Instantiate(form, 0)

	if metas.Cardinal() != 1 {
		t.Fatalf("wrong number of metavariables: %v", metas.Cardinal())
	}
	neg, ok := instantiated.GetForm().(AST.Not)
	if !ok {
		t.Fatalf("the negation was lost: %v", instantiated.GetForm().ToString())
	}
	p, ok := neg.GetForm().(AST.Pred)
	if !ok {
		t.Fatalf("the existential survived instantiation: %v", instantiated.GetForm().ToString())
	}
	if _, ok := p.GetArgs().At(0).(AST.Meta); !ok {
		t.Errorf("instantiation did not produce a metavariable: %v", p.ToString())
	}
}

/*
The two rules on one formula: forall x. (P(x) => forall y. exists z. R(z, y)).
The inner existential is skolemized under a metavariable that the gamma rule put
there, so the symbol has to take that metavariable as an argument -- the case
where a lost metavariable shows up as a symbol that looks constant.
*/
func TestBothRulesOnOneFormula(t *testing.T) {
	x, y, z := newVar("x"), newVar("y"), newVar("z")
	inner := AST.MakerAll(vars(y), AST.MakerEx(vars(z), pred("R", asTerm(z), asTerm(y))))
	var form AST.Form = AST.MakerAll(vars(x), AST.MakerImp(pred("P", asTerm(x)), inner))

	// gamma on x
	_, metas := Core.Instantiate(
		Core.MakeFormAndTerm(form, Lib.NewList[AST.Term]()), 0)
	if metas.Cardinal() != 1 {
		t.Fatalf("instantiating x gave %v metavariables", metas.Cardinal())
	}

	// gamma on y, then delta on z
	body := form.(AST.All).GetForm().(AST.Imp).GetF2()
	instantiated, metasY := Core.Instantiate(
		Core.MakeFormAndTerm(body, Lib.NewList[AST.Term]()), 0)
	if metasY.Cardinal() != 1 {
		t.Fatalf("instantiating y gave %v metavariables", metasY.Cardinal())
	}

	branchMetas := Lib.EmptySet[AST.Meta]().Add(metasY.Elements().At(0))
	skolemized := Core.Skolemize(instantiated.GetForm(), branchMetas)

	p, ok := skolemized.(AST.Pred)
	if !ok {
		t.Fatalf("skolemisation left a quantifier: %v", skolemized.ToString())
	}
	if p.GetArgs().Len() != 2 {
		t.Fatalf("R should still take two arguments: %v", p.ToString())
	}
	fun, ok := p.GetArgs().At(0).(AST.Fun)
	if !ok {
		t.Fatalf("z was not skolemized: %v", p.ToString())
	}
	if fun.GetArgs().Len() != 1 {
		t.Errorf("the symbol for z should take y's metavariable, got %v", fun.ToString())
	}
	if _, ok := p.GetArgs().At(1).(AST.Meta); !ok {
		t.Errorf("y should be a metavariable: %v", p.ToString())
	}
}
