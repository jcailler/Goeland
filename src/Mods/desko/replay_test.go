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

package desko

import (
	"slices"
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Search"
)

type fake_proof struct {
	applied_on AST.Form
	rule       Search.TableauxRule
	results    Lib.List[Lib.List[AST.Form]]
	term       Lib.Option[Lib.Either[AST.Ty, AST.Term]]
	children   Lib.List[Search.IProof]
}

func (p fake_proof) AppliedOn() AST.Form                          { return p.applied_on }
func (p fake_proof) RuleApplied() Search.TableauxRule             { return p.rule }
func (p fake_proof) ResultFormulas() Lib.List[Lib.List[AST.Form]] { return p.results }
func (p fake_proof) Children() Lib.List[Search.IProof]            { return p.children }
func (p fake_proof) RewrittenWith() Lib.Option[AST.Form]          { return Lib.MkNone[AST.Form]() }
func (p fake_proof) TermGenerated() Lib.Option[Lib.Either[AST.Ty, AST.Term]] {
	return p.term
}
func (p fake_proof) ToString() string { return "" }

func cst(name string) AST.Fun {
	return AST.MakerFun(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.NewList[AST.Term]())
}

func pred(name string, args ...AST.Term) AST.Form {
	return AST.MakerPred(AST.MakerId(name), Lib.NewList[AST.Ty](), Lib.MkListV(args...))
}

func no_term() Lib.Option[Lib.Either[AST.Ty, AST.Term]] {
	return Lib.MkNone[Lib.Either[AST.Ty, AST.Term]]()
}

func rule(on AST.Form, r Search.TableauxRule, result AST.Form, below Search.IProof) Search.IProof {
	return fake_proof{
		applied_on: on,
		rule:       r,
		results:    Lib.MkListV(Lib.MkListV(result)),
		term:       no_term(),
		children:   Lib.MkListV(below),
	}
}

// A branch where a gamma rule on gamma_on gives a formula holding sk before the
// delta that introduces sk, as unification does in an inner proof.
func branch(gamma_on, delta_on AST.Form, sk AST.Fun, holding_sk AST.Form) Search.IProof {
	closure := fake_proof{
		applied_on: AST.MakerTop(),
		rule:       Search.RuleClosure,
		results:    Lib.NewList[Lib.List[AST.Form]](),
		term:       no_term(),
		children:   Lib.NewList[Search.IProof](),
	}
	delta := fake_proof{
		applied_on: delta_on,
		rule:       Search.RuleNotAll,
		results:    Lib.MkListV(Lib.MkListV[AST.Form](AST.MakerNot(pred("r", sk)))),
		term:       Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](sk)),
		children:   Lib.MkListV[Search.IProof](closure),
	}
	return rule(gamma_on, Search.RuleAll, holding_sk, delta)
}

func rules_down(s *GS3Sequent) []Search.TableauxRule {
	rules := []Search.TableauxRule{}
	for {
		rules = append(rules, s.rule)
		if s.children.Len() == 0 {
			return rules
		}
		s = s.children.At(0)
	}
}

// The two deltas of one inner Skolem symbol each replay the gamma rule of their own branch.
func TestTheDeltasOfOneSymbolKeepTheirOwnBranch(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	sk := cst("sk")
	delta_on := AST.MakerNot(pred("all_r"))
	left := branch(pred("all_q"), delta_on, sk, pred("q", sk))
	right := branch(pred("all_s"), delta_on, sk, pred("s", sk))
	proof := fake_proof{
		applied_on: pred("a_or_b"),
		rule:       Search.RuleOr,
		results:    Lib.MkListV(Lib.MkListV(pred("a")), Lib.MkListV(pred("b"))),
		term:       no_term(),
		children:   Lib.MkListV(left, right),
	}

	root := MakeDeskolemizedProof(proof)

	want := []Search.TableauxRule{
		Search.RuleAll, Search.RuleWeaken, Search.RuleNotAll, Search.RuleAll, Search.RuleClosure,
	}
	for i, side := range []string{"left", "right"} {
		if got := rules_down(root.children.At(i)); !slices.Equal(got, want) {
			t.Errorf("%s branch: rules %v, want %v (gamma, weaken, delta, gamma replayed, closure)", side, got, want)
		}
	}
}

// Three instances of one subformula, which share its index, are all on the branch, and the gamma rule on the first is replayed after the delta.
func TestInstancesSharingAnIndexAreAllOnTheBranch(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	index := AST.MakerIndexFormula()
	instance := func(c string) AST.Form {
		return AST.MakePred(index, AST.MakerId("p"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](cst(c)))
	}
	sk := cst("sk")

	// The gamma rule on p(a) introduces q(sk), and two more instances of p are applied on below it, before the delta.
	tail := branch(instance("c"), AST.MakerNot(pred("all_r")), sk, pred("s"))
	middle := rule(instance("b"), Search.RuleNotNot, pred("t"), tail)
	proof := rule(instance("a"), Search.RuleAll, pred("q", sk), middle)

	root := MakeDeskolemizedProof(proof)

	got := rules_down(root)
	replayed := false
	for i, r := range got {
		if r == Search.RuleNotAll {
			replayed = i+1 < len(got) && got[i+1] == Search.RuleAll
		}
	}
	if !replayed {
		t.Errorf("rules %v: the gamma rule on p(a) is not replayed after the delta", got)
	}
}
