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
)

// A Skolem term the proof clears prints the default term, as before its introduction.
func TestAClearedSkolemTermIsForgotten(t *testing.T) {
	AST.Init()

	sk := AST.MakerFun(AST.MakerId("sk"), Lib.NewList[AST.Ty](), Lib.NewList[AST.Term]())
	term := Lib.MkRight[AST.Ty, AST.Term](AST.Term(sk))
	eps := EmptyEpsilon(
		Lib.EmptySet[AST.Term](),
		func(t AST.Term) AST.Term { return t },
		func(t AST.Ty) AST.Ty { return t },
		func(Lib.Either[AST.Ty, AST.Term]) string { return "" },
	)

	eps.Generate(Lib.MkSome(term))
	// A replayed delta introduces the term a second time.
	eps.Generate(Lib.MkSome(term))
	if got := eps.Instantiate("I", "I", Lib.MkSome(term)); got != "sk" {
		t.Fatalf("the introduced term prints %q, want its name", got)
	}

	eps.Forget(term)
	if eps.Introduced(term) {
		t.Errorf("the cleared term is still introduced")
	}
	if got := eps.Instantiate("I", "I", Lib.MkSome(term)); got != "I" {
		t.Errorf("the cleared term prints %q, want the default I", got)
	}
}
