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

package rocq

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Mods/CertifUtils"
	"github.com/GoelandProver/Goeland/Search"
)

type weakening struct {
	term Lib.Option[Lib.Either[AST.Ty, AST.Term]]
}

func (w weakening) AppliedOn() AST.Form              { return AST.MakerTop() }
func (w weakening) RuleApplied() Search.TableauxRule { return Search.RuleWeaken }
func (w weakening) ResultFormulas() Lib.List[Lib.List[AST.Form]] {
	return Lib.NewList[Lib.List[AST.Form]]()
}
func (w weakening) Children() Lib.List[Search.IProof]   { return Lib.NewList[Search.IProof]() }
func (w weakening) RewrittenWith() Lib.Option[AST.Form] { return Lib.MkNone[AST.Form]() }
func (w weakening) TermGenerated() Lib.Option[Lib.Either[AST.Ty, AST.Term]] {
	return w.term
}
func (w weakening) ToString() string { return "" }

// Rewriting p(a) with ! [x] : (p(x) <=> q(x)) keeps p(a), which desko may weaken afterwards, and gives q(a) a hypothesis of its own.
func TestARewritingKeepsTheRewrittenAtom(t *testing.T) {
	AST.Init()
	pred := func(name string, arg AST.Term) AST.Form {
		return AST.MakerPred(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.MkListV(arg))
	}
	x := AST.MakerTypedVar("x", AST.TIndividual())
	a := AST.MakerConst(AST.MakerId("a"))
	rule := AST.MakerAll(Lib.MkListV(x), AST.MakerEqu(pred("p", x.ToBoundVar()), pred("q", x.ToBoundVar())))

	_, children := rewriteStep(Lib.MkSome[AST.Form](rule), Lib.MkListV[AST.Form](rule, pred("p", a)), 1, pred("q", a))
	if hyps := children[0]; hyps.Len() != 3 || !hyps.At(1).Equals(pred("p", a)) || !hyps.At(2).Equals(pred("q", a)) {
		t.Fatalf("expected p(a) kept and q(a) after it, got %s", Lib.ListToString(children[0], ", ", ""))
	}
}

// The weakening of a Skolem term clears it, and the printer forgets it.
func TestTheWeakeningOfASkolemTermForgetsIt(t *testing.T) {
	AST.Init()

	sk := AST.MakerFun(AST.MakerId("sk"), Lib.NewList[AST.Ty](), Lib.NewList[AST.Term]())
	term := Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](AST.Term(sk)))
	eps := CertifUtils.EmptyEpsilon(
		Lib.EmptySet[AST.Term](),
		func(t AST.Term) AST.Term { return t },
		func(t AST.Ty) AST.Ty { return t },
		getConstantName,
	)
	eps.Generate(term)

	got, _, eps := makeStep(weakening{term: term}, Lib.NewList[AST.Form](), eps)
	if got != "clear sk." {
		t.Errorf("the weakening prints %q, want \"clear sk.\"", got)
	}
	if eps.Introduced(term.(Lib.Some[Lib.Either[AST.Ty, AST.Term]]).Val) {
		t.Errorf("the cleared term is still introduced")
	}
}
