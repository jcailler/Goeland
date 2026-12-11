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

package CertifUtils

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Typing"
)

// An instance f(sk) of type new, with f : $i > new and sk not introduced yet, takes for sk an element of $i.
func TestDefaultFollowsTheTypeOfTheReplacedTerm(t *testing.T) {
	AST.InitDebugger()
	Typing.InitDebugger()
	AST.Init()
	Typing.Init()
	newTy := AST.MkTyConst("new")
	Typing.AddToGlobalEnv("f", AST.MkTyFunc(AST.TIndividual(), newTy))
	f := func(arg AST.Term) AST.Term {
		return AST.MakerFun(AST.MakerId("f"), Lib.NewList[AST.Ty](), Lib.MkListV(arg))
	}
	ground := Lib.EmptySet[AST.Term]().Add(f(AST.MakerConst(AST.MakerId("c"))))
	e := EmptyEpsilon(ground, func(tm AST.Term) AST.Term { return tm }, func(ty AST.Ty) AST.Ty { return ty }, nil)
	inhabitant := func(ty AST.Ty) string {
		if ty.Equals(newTy) {
			return "goeland_I_new"
		}
		return "goeland_I"
	}

	instance := Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](f(AST.MakerConst(AST.MakerId("sk")))))
	if got := e.InstantiateOf("T", inhabitant, newTy, instance); got != "f(goeland_I)" {
		t.Fatalf("f(sk) printed %s, sk is of type $i", got)
	}
}

// A Skolem term whose arguments equality rewrote, sk(b) for sk(a), still gets the witness of its delta step.
func TestWitnessIsFoundBySymbol(t *testing.T) {
	AST.Init()
	sk := func(arg string) Lib.Option[Lib.Either[AST.Ty, AST.Term]] {
		tm := AST.MakerFun(AST.MakerId("sk"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](AST.MakerConst(AST.MakerId(arg))))
		return Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](tm))
	}
	witness := AST.MakerConst(AST.MakerId("w"))
	e := EmptyEpsilon(Lib.EmptySet[AST.Term](), func(AST.Term) AST.Term { return witness }, func(ty AST.Ty) AST.Ty { return ty }, nil)
	e.Generate(sk("a"))

	if got := e.Instantiate("T", "I", sk("b")); got != witness.ToString() {
		t.Fatalf("sk(b) printed %s instead of the witness of sk(a)", got)
	}
}
