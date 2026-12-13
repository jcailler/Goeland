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

// The rules from node down its first children, with the formulas they apply on.
func applied_down(s *GS3Sequent) []string {
	res := []string{}
	for {
		res = append(res, s.rule.ToString()+" "+s.appliedOn.ToString())
		if s.children.Len() == 0 {
			return res
		}
		s = s.children.At(0)
	}
}

// replayed_other_child finds, on the first branch, the second application of
// the beta rule on beta_on (the replay) and returns its other child.
func replayed_other_child(root *GS3Sequent, beta_on AST.Form) *GS3Sequent {
	seen := 0
	for s := root; s.children.Len() > 0; s = s.children.At(0) {
		if s.children.Len() > 1 && s.appliedOn.Equals(beta_on) {
			seen++
			if seen == 2 {
				return s.children.At(1)
			}
		}
	}
	return nil
}

func closure() Search.IProof {
	return fake_proof{
		applied_on: AST.MakerTop(),
		rule:       Search.RuleClosure,
		results:    Lib.NewList[Lib.List[AST.Form]](),
		term:       no_term(),
		children:   Lib.NewList[Search.IProof](),
	}
}

func delta(on AST.Form, sk AST.Term, result AST.Form, below Search.IProof) Search.IProof {
	return fake_proof{
		applied_on: on,
		rule:       Search.RuleNotAll,
		results:    Lib.MkListV(Lib.MkListV(result)),
		term:       Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](sk)),
		children:   Lib.MkListV(below),
	}
}

// An equivalence p_equ_q: its first child gets first and goes on with left, its second child gets q and goes on with a step and second.
func beta(first Lib.List[AST.Form], left, second Search.IProof) Search.IProof {
	return fake_proof{
		applied_on: pred("p_equ_q"),
		rule:       Search.RuleEqu,
		results:    Lib.MkListV(first, Lib.MkListV(pred("q"))),
		term:       no_term(),
		children:   Lib.MkListV(left, rule(pred("q"), Search.RuleNotNot, pred("q2"), second)),
	}
}

// other_child_steps gives the steps of the other child of the beta replayed on the first branch.
func other_child_steps(t *testing.T, proof Search.IProof) []string {
	other := replayed_other_child(MakeDeskolemizedProof(proof), pred("p_equ_q"))
	if other == nil {
		t.Fatal("the beta rule is not replayed after the delta of d")
	}
	return applied_down(other)
}

// The other child of the beta replayed after the delta of d weakens r(g), introduced below the beta, and keeps the exclusive result of the delta of d.
func TestTheOtherChildOfAReplayedBetaDropsForeignFormulas(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g := cst("d"), cst("g")
	on_d, d_result := AST.MakerNot(pred("all_d")), AST.MakerNot(pred("s", d))
	proof := beta(
		Lib.MkListV(pred("p", d)),
		// The branch of the delta of d: r(g) comes in below the beta.
		rule(pred("all_r"), Search.RuleAll, pred("r", g), delta(on_d, d, d_result, closure())),
		// The other child: the delta of d again, the delta of g.
		delta(on_d, d, d_result, delta(AST.MakerNot(pred("all_g")), g, AST.MakerNot(pred("t", g)), closure())),
	)

	got := other_child_steps(t, proof)
	want := []string{"Weakening r(g)", "AlphaNotNot q", "DeltaNotAll ~all_g", "Closure $true"}
	if !slices.Equal(got, want) {
		t.Errorf("other child: %v, want %v", got, want)
	}
}

// On the other child of a replayed beta, a result the beta gave to the followed child is foreign and goes before its first step.
func TestTheOtherChildDropsTheResultsOfTheFollowedChild(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g := cst("d"), cst("g")
	// Only p(d) is weakened before the delta of d, s(g) stays.
	proof := beta(
		Lib.MkListV(pred("p", d), pred("s", g)),
		delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("r", d)), closure()),
		delta(AST.MakerNot(pred("all_g")), g, AST.MakerNot(pred("t", g)), closure()),
	)

	got := other_child_steps(t, proof)
	want := []string{"Weakening s(g)", "AlphaNotNot q", "DeltaNotAll ~all_g", "Closure $true"}
	if !slices.Equal(got, want) {
		t.Errorf("other child: %v, want %v", got, want)
	}
}

// A formula introduced above the beta is natural on the other child and stays there, though it mentions a symbol the child introduces later.
func TestANaturalFormulaStaysOnTheOtherChild(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g := cst("d"), cst("g")
	proof := rule(pred("all_s"), Search.RuleAll, pred("s", g), beta(
		Lib.MkListV(pred("p", d)),
		delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("r", d)), closure()),
		delta(AST.MakerNot(pred("all_g")), g, AST.MakerNot(pred("t", g)), closure()),
	))

	got := other_child_steps(t, proof)
	want := []string{"AlphaNotNot q", "Weakening s(g)", "DeltaNotAll ~all_g"}
	if len(got) < len(want) || !slices.Equal(got[:len(want)], want) {
		t.Errorf("other child: %v, want it to start with %v", got, want)
	}
}

// A delta result whose term holds a symbol the other child introduces later is not exclusive: f(c) does not exclude c.
func TestADeltaResultOnALaterSymbolIsWeakened(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g := cst("d"), cst("g")
	h := AST.MakerFun(AST.MakerId("h"), Lib.NewList[AST.Ty](), Lib.MkListV[AST.Term](g))
	proof := beta(
		Lib.MkListV(pred("p", d)),
		delta(AST.MakerNot(pred("all_h")), h, AST.MakerNot(pred("u", h)),
			delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("s", d)), closure())),
		delta(AST.MakerNot(pred("all_g")), g, AST.MakerNot(pred("t", g)), closure()),
	)

	got := other_child_steps(t, proof)
	want := []string{"Weakening ~u(h(g))", "AlphaNotNot q", "DeltaNotAll ~all_g", "Closure $true"}
	if !slices.Equal(got, want) {
		t.Errorf("other child: %v, want %v", got, want)
	}
}

// The term of a weakened delta result goes with it when the other child introduces it again and no kept formula mentions it.
func TestRule2ClearsTheTermOfAWeakenedDeltaResult(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g, k := cst("d"), cst("g"), cst("k")
	on_k, k_result := AST.MakerNot(pred("all_k")), AST.MakerNot(pred("w", k, g))
	proof := beta(
		Lib.MkListV(pred("p", d)),
		delta(on_k, k, k_result,
			delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("s", d)), closure())),
		delta(on_k, k, k_result,
			delta(AST.MakerNot(pred("all_g")), g, AST.MakerNot(pred("t", g)), closure())),
	)

	got := other_child_steps(t, proof)
	want := []string{"Weakening ~w(k, g)", "Weakening $true", "AlphaNotNot q", "DeltaNotAll ~all_k"}
	if len(got) < len(want) || !slices.Equal(got[:len(want)], want) {
		t.Errorf("other child: %v, want it to start with %v", got, want)
	}

	// With v(k), introduced above the beta, the term stays.
	got = other_child_steps(t, rule(pred("all_v"), Search.RuleAll, pred("v", k), proof))
	want = []string{"Weakening ~w(k, g)", "AlphaNotNot q"}
	if len(got) < len(want) || !slices.Equal(got[:len(want)], want) {
		t.Errorf("other child with v(k): %v, want it to start with %v", got, want)
	}
}

// A delta records its term on the path, for a later delta of the same term to clear it first.
func TestADeltaRecordsItsTermOnThePath(t *testing.T) {
	AST.Init()
	InitDebugger()

	k := cst("k")
	infos := gen_apply_rule(
		new(GS3Sequent),
		delta(AST.MakerNot(pred("all_k")), k, AST.MakerNot(pred("r", k)), closure()),
		empty_proof_info(),
		Lib.NewList[AST.Form](),
	)
	if !Lib.ListMem(AST.Term(k), infos[0].terms) {
		t.Errorf("terms of the path after the delta: %s, want k", Lib.ListToString(infos[0].terms, ", ", "[]"))
	}
}

// A delta whose term the path still holds clears it before introducing it again.
func TestADeltaClearsItsTermBeforeIntroducingItAgain(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	k := cst("k")
	for _, held := range []bool{true, false} {
		info := empty_proof_info()
		if held {
			info.terms.Append(k)
		}
		root := new(GS3Sequent)
		desko_inner(root, delta(AST.MakerNot(pred("all_k")), k, AST.MakerNot(pred("r", k)), closure()), info)
		got := rules_down(root)
		_, has_term := generated_term(root.termGenerated)
		cleared := got[0] == Search.RuleWeaken && has_term
		if cleared != held {
			t.Errorf("term held: %v, rules %v: the term is cleared first: %v", held, got, cleared)
		}
	}
}

// A delta on a type has nothing to deskolemize and is replayed as it is.
func TestADeltaOnATypeIsReplayed(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)
	anomaly := raise_anomaly
	raise_anomaly = func(msg string) { t.Fatalf("anomaly: %s", msg) }
	defer func() { raise_anomaly = anomaly }()

	on_type := fake_proof{
		applied_on: AST.MakerNot(pred("all_types")),
		rule:       Search.RuleNotAll,
		results:    Lib.MkListV(Lib.MkListV[AST.Form](AST.MakerNot(pred("r")))),
		term:       Lib.MkSome(Lib.MkLeft[AST.Ty, AST.Term](AST.MkTyConst("sk_ty"))),
		children:   Lib.MkListV(closure()),
	}
	root := new(GS3Sequent)
	desko_inner(root, on_type, empty_proof_info())

	want := []Search.TableauxRule{Search.RuleNotAll, Search.RuleClosure}
	if got := rules_down(root); !slices.Equal(got, want) {
		t.Errorf("rules %v, want %v", got, want)
	}
}

// A rule two of whose results are weakened before a delta is replayed once.
func TestARuleIsReplayedOnce(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d := cst("d")
	proof := beta(
		Lib.MkListV(pred("p", d), pred("s", d)),
		delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("r", d)), closure()),
		closure(),
	)

	got := applied_down(MakeDeskolemizedProof(proof))
	want := []string{
		"BetaEqu p_equ_q", "Weakening p(d)", "Weakening s(d)", "DeltaNotAll ~all_d", "BetaEqu p_equ_q", "Closure $true",
	}
	if !slices.Equal(got, want) {
		t.Errorf("first branch: %v, want %v", got, want)
	}
}

// Two instances of one gamma formula weakened before a delta are both replayed.
func TestTwoInstancesOfAGammaAreBothReplayed(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d := cst("d")
	proof := rule(pred("all_x"), Search.RuleAll, pred("x", d),
		rule(pred("all_x"), Search.RuleAll, pred("y", d),
			delta(AST.MakerNot(pred("all_d")), d, AST.MakerNot(pred("r", d)), closure())))

	got := applied_down(MakeDeskolemizedProof(proof))
	want := []string{
		"GammaAll all_x", "GammaAll all_x", "Weakening x(d)", "Weakening y(d)", "DeltaNotAll ~all_d",
		"GammaAll all_x", "GammaAll all_x", "Closure $true",
	}
	if !slices.Equal(got, want) {
		t.Errorf("branch: %v, want %v", got, want)
	}
}
