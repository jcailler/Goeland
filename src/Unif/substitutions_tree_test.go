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

package Unif

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
)

// A tree's X against an atom's g(X, a), with X |-> g(X, b) already found, has no unifier; unifying X with X followed X |-> g(X, a) forever.
func TestTreeMetaBoundToATermHoldingIt(t *testing.T) {
	AST.Init()
	InitDebugger()
	x := AST.MakerMeta("X", 1, AST.TIndividual())
	g := func(c string) AST.Term {
		return AST.MakerFun(AST.MakerId("g"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x, AST.MakerConst(AST.MakerId(c))))
	}
	tree := AST.MakerPred(AST.MakerId("p"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](x))
	found := Substitutions{}
	found.Set(x, g("b"))
	if res := computeSubstitutions([]SubstPair{MakeSubstPair(0, g("a"))}, found, tree); !res.Equals(Failure()) {
		t.Fatalf("X = g(X, a) has no unifier, got %s", res.ToString())
	}
}
