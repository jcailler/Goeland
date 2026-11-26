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
* This file contains the tests on equality.
**/

package equality

import (
	"os"
	"testing"
	"time"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Mods/equality/eqStruct"
	typing "github.com/GoelandProver/Goeland/Typing"
	"github.com/GoelandProver/Goeland/Unif"
)

// Code trees
var tp, tn Unif.DataStructure

// Id
var p_id AST.Id
var g_id AST.Id
var f_id AST.Id
var a_id AST.Id
var b_id AST.Id
var c_id AST.Id
var d_id AST.Id
var c1_id AST.Id
var c2_id AST.Id
var h_id AST.Id

// Meta
var x AST.Meta
var y AST.Meta
var z AST.Meta
var z1 AST.Meta
var z2 AST.Meta
var z3 AST.Meta

// Const
var a AST.Term
var b AST.Term
var c AST.Term
var d AST.Term
var c1 AST.Term
var c2 AST.Term

// Fun
var gx AST.Term
var ga AST.Term
var fx AST.Term
var fy AST.Term
var fa AST.Term
var fb AST.Term
var fc AST.Term

var ggx AST.Term
var gga AST.Term
var gfy AST.Term
var gfa AST.Term
var fxy AST.Term
var fyz AST.Term
var ffx AST.Term
var fxa AST.Term
var fay AST.Term
var fab AST.Term
var fbc AST.Term
var fcd AST.Term

var gggx AST.Term

var f_fxy_z AST.Term
var f_x_fyz AST.Term
var f_fab_c AST.Term
var f_a_fbc AST.Term

// Equalities
var eq_x_y AST.Pred
var eq_x_a AST.Pred
var eq_y_a AST.Pred
var eq_z1_c1 AST.Pred
var eq_z1_c2 AST.Pred
var eq_z2_c1 AST.Pred
var eq_z3_c1 AST.Pred
var eq_gx_fx AST.Pred
var eq_ggx_fa AST.Pred
var eq_gfy_y AST.Pred
var eq_fa_a AST.Pred
var eq_b_c AST.Pred
var eq_a_b AST.Pred
var eq_a_c AST.Pred
var eq_b_d AST.Pred
var eq_x_d AST.Pred

// Inequalites
var neq_x_a AST.Form
var neq_a_b AST.Form
var neq_a_d AST.Form
var neq_gggx_x AST.Form
var neq_fx_a AST.Form
var neq_fx_x AST.Form
var neq_fab_fcd AST.Form
var neq_fb_fc AST.Form

// Form
var pggab AST.Form
var pac AST.Form
var pa AST.Form
var pb AST.Form
var not_pc AST.Form
var pab AST.Form
var pax AST.Form
var not_pcd AST.Form

func initTestVariable() {
	// Id
	p_id = AST.MakerId("P")
	g_id = AST.MakerId("g")
	f_id = AST.MakerId("f")
	a_id = AST.MakerId("a")
	b_id = AST.MakerId("b")
	c_id = AST.MakerId("c")
	d_id = AST.MakerId("d")
	c1_id = AST.MakerId("c1")
	c2_id = AST.MakerId("c2")
	// A symbol has one type, so the binary f is h.
	h_id = AST.MakerId("h")

	// Meta
	x = AST.MakerMeta("X", -1, AST.TIndividual())
	y = AST.MakerMeta("Y", -1, AST.TIndividual())
	z = AST.MakerMeta("Z", -1, AST.TIndividual())
	z1 = AST.MakerMeta("Z1", -1, AST.TIndividual())
	z2 = AST.MakerMeta("Z2", -1, AST.TIndividual())
	z3 = AST.MakerMeta("Z3", -1, AST.TIndividual())

	// Const
	a = AST.MakerConst(a_id)
	b = AST.MakerConst(b_id)
	c = AST.MakerConst(c_id)
	d = AST.MakerConst(d_id)
	c1 = AST.MakerConst(c1_id)
	c2 = AST.MakerConst(c2_id)

	// Fun
	gx = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x))
	ga = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	fx = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x))
	fy = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y))
	fa = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	fb = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](b))
	fc = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](c))

	ggx = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](gx))
	gga = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](ga))
	gfy = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fy))
	gfa = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fa))
	fxy = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, y))
	fyz = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y, z))
	ffx = AST.MakerFun(f_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fx))
	fxa = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, a))
	fay = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, y))
	fab = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, b))
	fbc = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](b, c))
	fcd = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](c, d))

	gggx = AST.MakerFun(g_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](ggx))

	f_fxy_z = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fxy, z))
	f_x_fyz = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, fyz))
	f_fab_c = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fab, c))
	f_a_fbc = AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, fbc))

	// Equalities
	eq_x_y = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, y))
	eq_x_a = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, a))
	eq_y_a = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](y, a))
	eq_z1_c1 = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z1, c1))
	eq_z1_c2 = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z1, c2))
	eq_z2_c1 = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z2, c1))
	eq_z3_c1 = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](z3, c1))

	eq_ggx_fa = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](ggx, fa))
	eq_gfy_y = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](gfy, y))
	eq_gx_fx = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](gx, fx))
	eq_fa_a = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fa, a))
	eq_a_b = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, b))
	eq_b_c = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](b, c))
	eq_a_c = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, c))
	eq_b_d = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](b, d))
	eq_x_d = AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, d))

	// Inequalites
	neq_x_a = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, a)))
	neq_a_b = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, b)))
	neq_a_d = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, d)))
	neq_gggx_x = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](gggx, x)))
	neq_fx_a = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fx, a)))
	neq_fx_x = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fx, x)))
	neq_fab_fcd = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fab, fcd)))
	neq_fb_fc = AST.MakerNot(AST.MakerPred(AST.Id_eq, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](fb, fc)))

	// Predicates
	pggab = AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](gga, b))
	pac = AST.MakerNot(AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, c)))
	pa = AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a))
	pb = AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](b))
	not_pc = AST.MakerNot(AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](c)))
	pab = AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, b))
	pax = AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](a, x))
	not_pcd = AST.MakerNot(AST.MakerPred(p_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](c, d)))
}

func declareTestSymbols() {
	i := AST.TIndividual()
	for _, name := range []string{"a", "b", "c", "d", "c1", "c2"} {
		typing.AddToGlobalEnv(name, i)
	}
	typing.AddToGlobalEnv("f", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i)), i))
	typing.AddToGlobalEnv("g", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i)), i))
	typing.AddToGlobalEnv("h", AST.MkTyFunc(AST.MkTyProd(Lib.MkListV(i, i)), i))
}

func initCodeTreesTests(lf Lib.List[AST.Form]) (Unif.DataStructure, Unif.DataStructure) {
	tp = Unif.NewNode()
	tn = Unif.NewNode()
	tp = tp.MakeDataStruct(lf, true)
	tn = tn.MakeDataStruct(lf, false)
	return tp, tn
}

func TestMain(m *testing.M) {
	AST.InitDebugger()
	typing.InitDebugger()
	Unif.InitDebugger()
	InitDebugger()
	Glob.SetStart(time.Now())
	AST.Init()
	typing.Init()
	Enable()
	declareTestSymbols()
	initTestVariable()
	code := m.Run()
	os.Exit(code)
}

/* Test apply substitution */

func TestAS(t *testing.T) {
	/**
	* Problème : <[X = Y], X, Y>
	* Substitution : (Y, a)
	**/

	// Original problem
	lf := Lib.MkListV[AST.Form](eq_x_y)
	tp, tn = initCodeTreesTests(lf)
	eq := retrieveEqualities(tp.Copy())
	ep := makeEqualityProblem(eq, x, y, makeEmptyConstraintStruct())

	// Expected problem
	lf2 := Lib.MkListV[AST.Form](eq_x_a)
	tp, tn = initCodeTreesTests(lf2)
	eq2 := retrieveEqualities(tp.Copy())
	expected_ep := makeEqualityProblem(eq2, x, a, makeEmptyConstraintStruct())

	s := Unif.MakeEmptySubstitution()
	s.Set(y, a)
	new_ep := ep.applySubstitution(s)

	t.Logf("Current EP : %v", new_ep.ToString())
	t.Logf("Expected : %v", expected_ep.ToString())
}

/*** Test constraints ***/
func TestConstraints1(t *testing.T) {
	/* Not consistant */
	tp_ffx_x := eqStruct.MakeTermPair(ffx, x)
	constraint_ffx_x := MakeConstraint(PREC, tp_ffx_x)
	cs := makeEmptyConstraintStruct()
	append := cs.appendIfConsistant(constraint_ffx_x)

	if append || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected not consistant and empty PREC list", append, cs.getPrec().toString())
	}
}

func TestConstraints2(t *testing.T) {
	/* Consistant but useless */
	tp_x_ffx := eqStruct.MakeTermPair(x, ffx)
	constraint_x_ffx := MakeConstraint(PREC, tp_x_ffx)
	cs := makeEmptyConstraintStruct()
	append := cs.appendIfConsistant(constraint_x_ffx)

	if !append || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", append, cs.getPrec().toString())
	}
}

func TestConstraints3(t *testing.T) {
	/* Not consistant: f is above a in the precedence */

	tp_fx_a := eqStruct.MakeTermPair(fx, a)
	constraint_fx_a := MakeConstraint(PREC, tp_fx_a)
	cs := makeEmptyConstraintStruct()

	append := cs.appendIfConsistant(constraint_fx_a)
	if append || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected not consistant and empty PREC list", append, cs.getPrec().toString())
	}
}

func TestConstaints4(t *testing.T) {
	/* First constraint is not consistant, second is consistant but useless */

	tp_fx_a := eqStruct.MakeTermPair(fx, a)
	constraint_fx_a := MakeConstraint(PREC, tp_fx_a)
	cs := makeEmptyConstraintStruct()

	res_constraint_1 := cs.appendIfConsistant(constraint_fx_a)
	if res_constraint_1 || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected not consistant and empty PREC list", res_constraint_1, cs.getPrec().toString())
	}

	tp_a_fx := eqStruct.MakeTermPair(a, fx)
	constraint_a_fx := MakeConstraint(PREC, tp_a_fx)
	res_constraint_2 := cs.appendIfConsistant(constraint_a_fx)
	if !res_constraint_2 || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", res_constraint_2, cs.getPrec().toString())
	}

}

func TestConstraints5(t *testing.T) {
	cs := makeEmptyConstraintStruct()

	/* Not consistant */
	tp_ffabc_fafbc := eqStruct.MakeTermPair(f_fab_c, f_a_fbc)
	constraint_ffabc_fafbc := MakeConstraint(PREC, tp_ffabc_fafbc)
	res_constraint_1 := cs.appendIfConsistant(constraint_ffabc_fafbc)
	if res_constraint_1 || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected not consistant and empty PREC list", res_constraint_1, cs.getPrec().toString())
	}

	/* Consistant but not relevant */
	tp_fafbc_ffabc := eqStruct.MakeTermPair(f_a_fbc, f_fab_c)
	constraint_fafbc_ffabc := MakeConstraint(PREC, tp_fafbc_ffabc)
	res_constraint_2 := cs.appendIfConsistant(constraint_fafbc_ffabc)
	if !res_constraint_2 || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", res_constraint_1, cs.getPrec().toString())
	}
}

func TestConstaintes6(t *testing.T) {
	cs := makeEmptyConstraintStruct()

	/* consistant but not relevant */
	tp_fxfyz_ffxyz := eqStruct.MakeTermPair(f_x_fyz, f_fxy_z)
	constraint_fafbc_ffabc := MakeConstraint(PREC, tp_fxfyz_ffxyz)
	append := cs.appendIfConsistant(constraint_fafbc_ffabc)
	if !append || len(cs.getPrec()) > 0 {
		t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", append, cs.getPrec().toString())
	}
}

func TestConstaintes7(t *testing.T) {
	cs := makeEmptyConstraintStruct()

	/* consistant, should return X,a and Y, b */
	tp_fxy_fab := eqStruct.MakeTermPair(fxy, fab)
	constraint_fxy_fab := MakeConstraint(EQ, tp_fxy_fab)
	// append :=
	cs.appendIfConsistant(constraint_fxy_fab)
	/*
		if !append || len(cs.getPrec()) > 0 {
			t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", append, cs.getPrec().toString())
		}
	*/
}

func TestConstaintes8(t *testing.T) {
	cs := makeEmptyConstraintStruct()

	/* consistant, should return X,a and Y, b */
	tp_fxa_fay := eqStruct.MakeTermPair(fxa, fay)
	constraint_fxa_fay := MakeConstraint(EQ, tp_fxa_fay)
	// append :=
	cs.appendIfConsistant(constraint_fxa_fay)
	/*
		if !append || len(cs.getPrec()) > 0 {
			t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", append, cs.getPrec().toString())
		}
	*/
}

func TestConstaintes9(t *testing.T) {
	cs := makeEmptyConstraintStruct()

	/* consistant, should return X,a and Y, b */
	tp_gga_ggx := eqStruct.MakeTermPair(gga, ggx)
	constraint_gga_ggx := MakeConstraint(PREC, tp_gga_ggx)
	// append :=
	cs.appendIfConsistant(constraint_gga_ggx)
	/*
		if !append || len(cs.getPrec()) > 0 {
			t.Fatalf("Error: %v and %v is not the expected PREC list. Expected consistant and empty PREC list", append, cs.getPrec().toString())
		}
	*/
}

func h2(l, r AST.Term) AST.Term {
	return AST.MakerFun(h_id, Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](l, r))
}

// Rewriting h(c, X) with h(A, B) = h(B, A), then back with a copy of it, cannot be ordered (SET874+1).
func TestCommutativityBackAndForthIsRefused(t *testing.T) {
	a1, b1 := AST.MakerMeta("A", -1, AST.TIndividual()), AST.MakerMeta("B", -1, AST.TIndividual())
	a2, b2 := AST.MakerMeta("A", -1, AST.TIndividual()), AST.MakerMeta("B", -1, AST.TIndividual())
	m := AST.MakerMeta("X", -1, AST.TIndividual())

	cs := makeEmptyConstraintStruct()
	for i, step := range []Constraint{
		MakeConstraint(PREC, eqStruct.MakeTermPair(h2(b1, a1), h2(a1, b1))),
		MakeConstraint(EQ, eqStruct.MakeTermPair(h2(a1, b1), h2(c, m))),
		MakeConstraint(PREC, eqStruct.MakeTermPair(h2(b2, a2), h2(a2, b2))),
	} {
		if !cs.appendIfConsistant(step) {
			t.Fatalf("step %d (%s) refused", i, step.toString())
		}
	}
	if cs.appendIfConsistant(MakeConstraint(EQ, eqStruct.MakeTermPair(h2(a2, b2), h2(m, c)))) {
		t.Fatalf("rewriting h(X, c) back into h(c, X) accepted: %s", cs.toString())
	}
}

// The two copies used the same way are accepted.
func TestCommutativityTwiceTheSameWayIsAccepted(t *testing.T) {
	a1, b1 := AST.MakerMeta("A", -1, AST.TIndividual()), AST.MakerMeta("B", -1, AST.TIndividual())
	a2, b2 := AST.MakerMeta("A", -1, AST.TIndividual()), AST.MakerMeta("B", -1, AST.TIndividual())
	m := AST.MakerMeta("X", -1, AST.TIndividual())

	cs := makeEmptyConstraintStruct()
	for i, step := range []Constraint{
		MakeConstraint(PREC, eqStruct.MakeTermPair(h2(b1, a1), h2(a1, b1))),
		MakeConstraint(EQ, eqStruct.MakeTermPair(h2(a1, b1), h2(c, m))),
		MakeConstraint(PREC, eqStruct.MakeTermPair(h2(b2, a2), h2(a2, b2))),
		MakeConstraint(EQ, eqStruct.MakeTermPair(h2(a2, b2), h2(c, m))),
	} {
		if !cs.appendIfConsistant(step) {
			t.Fatalf("step %d (%s) refused", i, step.toString())
		}
	}
}
