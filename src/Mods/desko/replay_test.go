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
		if s.rule == Search.RuleOr && s.appliedOn.Equals(beta_on) {
			seen++
			if seen == 2 {
				return s.children.At(1)
			}
		}
	}
	return nil
}

// The other child of the beta replayed after the delta of d weakens r(g), introduced below the beta, and keeps the exclusive result of the delta of d.
func TestTheOtherChildOfAReplayedBetaDropsForeignFormulas(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	d, g := cst("d"), cst("g")
	closure := fake_proof{
		applied_on: AST.MakerTop(),
		rule:       Search.RuleClosure,
		results:    Lib.NewList[Lib.List[AST.Form]](),
		term:       no_term(),
		children:   Lib.NewList[Search.IProof](),
	}
	delta := func(on AST.Form, sk AST.Fun, result AST.Form, below Search.IProof) Search.IProof {
		return fake_proof{
			applied_on: on,
			rule:       Search.RuleNotAll,
			results:    Lib.MkListV(Lib.MkListV(result)),
			term:       Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](sk)),
			children:   Lib.MkListV(below),
		}
	}
	on_d, on_g := AST.MakerNot(pred("all_d")), AST.MakerNot(pred("all_g"))
	d_result := AST.MakerNot(pred("s", d))
	// The branch of the delta of d: r(g) comes in below the beta.
	left := rule(pred("all_r"), Search.RuleAll, pred("r", g),
		delta(on_d, d, d_result, closure))
	// The other child: a step, the delta of d again, the delta of g.
	right := rule(pred("q"), Search.RuleNotNot, pred("q2"),
		delta(on_d, d, d_result,
			delta(on_g, g, AST.MakerNot(pred("t", g)), closure)))
	beta_on := pred("p_or_q")
	proof := fake_proof{
		applied_on: beta_on,
		rule:       Search.RuleOr,
		results:    Lib.MkListV(Lib.MkListV(pred("p", d)), Lib.MkListV(pred("q"))),
		term:       no_term(),
		children:   Lib.MkListV(left, right),
	}

	other := replayed_other_child(MakeDeskolemizedProof(proof), beta_on)
	if other == nil {
		t.Fatal("the beta rule is not replayed after the delta of d")
	}
	got := applied_down(other)
	want := []string{
		"Weakening r(g)", "AlphaNotNot q", "DeltaNotAll ~all_g", "Closure $true",
	}
	if !slices.Equal(got, want) {
		t.Fatalf("other child: %v, want %v", got, want)
	}
}

// A delta whose term the path still holds clears it before introducing it again.
func TestADeltaClearsItsTermBeforeIntroducingItAgain(t *testing.T) {
	AST.Init()
	InitDebugger()
	Glob.SetInnerSko(true)
	defer Glob.SetInnerSko(false)

	k := cst("k")
	term := Lib.MkSome(Lib.MkRight[AST.Ty, AST.Term](AST.Term(k)))
	closure := fake_proof{
		applied_on: AST.MakerTop(),
		rule:       Search.RuleClosure,
		results:    Lib.NewList[Lib.List[AST.Form]](),
		term:       no_term(),
		children:   Lib.NewList[Search.IProof](),
	}
	delta := fake_proof{
		applied_on: AST.MakerNot(pred("all_k")),
		rule:       Search.RuleNotAll,
		results:    Lib.MkListV(Lib.MkListV[AST.Form](AST.MakerNot(pred("r", k)))),
		term:       term,
		children:   Lib.MkListV[Search.IProof](closure),
	}

	for _, held := range []bool{true, false} {
		info := empty_proof_info()
		if held {
			info.terms.Append(k)
		}
		root := new(GS3Sequent)
		desko_inner(root, delta, info)
		got := rules_down(root)
		_, has_term := generated_term(root.termGenerated)
		cleared := got[0] == Search.RuleWeaken && has_term
		if cleared != held {
			t.Errorf("term held: %v, rules %v: the term is cleared first: %v", held, got, cleared)
		}
	}
}
