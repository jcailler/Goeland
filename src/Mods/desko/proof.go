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
 * This file deskolemizes an `IProof` into a `GS3Sequent`.
 **/

package desko

import (
	"fmt"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Search"
)

var label = "desko"
var debug Glob.Debugger
var debug_interrupt Glob.InterruptingDebugger
var raise_anomaly = func(msg string) { Glob.Anomaly(label, msg) }
var desko_delta StrategyRule

type proof_node struct {
	proof Search.IProof
	child int
	// The formulas the original proof's rules were applied on above this node, which a replay gives back to its other children.
	above Lib.List[AST.Form]
}

/* introduction records which rule introduced a formula of the context, matched by the formula and its occurrence, so that desko_inner replays that rule after a delta. */
type introduction struct {
	form AST.Form
	node proof_node
}

/* proof_info holds the context, the introductions of its formulas and above, the branch of the original proof down to the current node, searched with Equals. */
type proof_info struct {
	ctx               Lib.List[AST.Form]
	form_introduction []introduction
	above             Lib.List[AST.Form]
}

// below gives a fresh branch for the children of a rule applied on form, which siblings never share.
func below(above Lib.List[AST.Form], form AST.Form) Lib.List[AST.Form] {
	return Lib.MkListV(append(append([]AST.Form{}, above.GetSlice()...), form)...)
}

/* introduction_of gives the position of the earliest entry introducing form
that is not in taken. */
func (info proof_info) introduction_of(form AST.Form, taken map[int]bool) int {
	for i, intro := range info.form_introduction {
		if !taken[i] && intro.form.Equals(form) {
			return i
		}
	}
	raise_anomaly(fmt.Sprintf("No rule introduced %s on this branch", form.ToString()))
	return -1
}

type StrategyRule func(*GS3Sequent, Search.IProof, proof_info)

func InitDebugger() {
	debug = Glob.CreateDebugger(label)
	debug_interrupt = Glob.CreateInterruptingDebugger(label + "-interupt")
}

var MakeDeskolemizedProof = func(proof Search.IProof) *GS3Sequent {
	if Glob.IsOuterSko() {
		desko_delta = gen_replay
	} else if Glob.IsInnerSko() || Glob.IsPreInnerSko() {
		desko_delta = desko_inner
	} else {
		Glob.Fatal(label, "Unsupported Skolemization")
	}

	root := new(GS3Sequent)
	deskolemize_proof(root, proof, empty_proof_info())
	return root
}

func empty_proof_info() proof_info {
	return proof_info{
		ctx:               Lib.NewList[AST.Form](),
		form_introduction: []introduction{},
		above:             Lib.NewList[AST.Form](),
	}
}

func copy_proof_info(info proof_info) proof_info {
	intros := make([]introduction, len(info.form_introduction))
	copy(intros, info.form_introduction)
	return proof_info{ctx: Lib.ListCpy(info.ctx), form_introduction: intros, above: info.above}
}

func deskolemize_proof(
	node *GS3Sequent,
	proof Search.IProof,
	info proof_info,
) {
	switch Search.KindOfRule(proof.RuleApplied()) {
	case Search.KindClosure:
		node.appliedOn = proof.AppliedOn()
		node.rule = proof.RuleApplied()
	case Search.KindAlpha, Search.KindBeta, Search.KindGamma, Search.KindRew:
		gen_replay(node, proof, info)
	case Search.KindDelta:
		desko_delta(node, proof, info)
	case Search.KindStructural:
		if proof.RuleApplied() == Search.RuleReintro {
			info.above = below(info.above, proof.AppliedOn())
			deskolemize_proof(node, proof.Children().At(0), info)
		} else {
			raise_anomaly("Tableaux proofs should have no structural rules")
		}
	}
}

/* gen_apply_rule applies proof's rule to node, whose children get above, the original branch above the rule, extended with the formula the rule applies on. */
func gen_apply_rule(
	node *GS3Sequent,
	proof Search.IProof,
	info proof_info,
	above Lib.List[AST.Form],
) []proof_info {
	node.children = Lib.NewList[*GS3Sequent]()
	node.appliedOn = proof.AppliedOn()
	node.formsGenerated = proof.ResultFormulas()
	node.rule = proof.RuleApplied()
	node.termGenerated = proof.TermGenerated()
	node.rewriteWith = proof.RewrittenWith()
	child_infos := []proof_info{}
	for i := range proof.Children().GetSlice() {
		child_info := copy_proof_info(info)
		child_info.above = below(above, proof.AppliedOn())
		child_info.ctx.Append(node.formsGenerated.At(i).GetSlice()...)
		for _, f := range node.formsGenerated.At(i).GetSlice() {
			child_info.form_introduction = append(
				child_info.form_introduction,
				introduction{form: f, node: proof_node{proof: proof, child: i, above: above}},
			)
		}
		child := new(GS3Sequent)
		node.children.Append(child)
		child_infos = append(child_infos, child_info)
	}
	return child_infos
}

func gen_replay(
	node *GS3Sequent,
	proof Search.IProof,
	info proof_info,
) {
	infos := gen_apply_rule(node, proof, info, info.above)

	if len(infos) != node.Children().Len() {
		raise_anomaly("translated rule does not have the same number of children")
	}

	for i, child_proof := range proof.Children().GetSlice() {
		deskolemize_proof(node.children.At(i), child_proof, infos[i])
	}
}

func gen_weaken(
	node *GS3Sequent,
	term Lib.Option[Lib.Either[AST.Ty, AST.Term]],
	applied_on AST.Form,
) *GS3Sequent {
	node.termGenerated = term
	node.rewriteWith = Lib.MkNone[AST.Form]()
	node.appliedOn = applied_on
	node.rule = Search.RuleWeaken
	child := new(GS3Sequent)
	node.children = Lib.MkListV(child)
	return child
}

func desko_inner(
	node *GS3Sequent,
	proof Search.IProof,
	info proof_info,
) {
	var tm AST.Term
	switch t := proof.TermGenerated().(type) {
	case Lib.Some[Lib.Either[AST.Ty, AST.Term]]:
		switch term := t.Val.(type) {
		case Lib.Left[AST.Ty, AST.Term]:
			// Shortcut: Skolemized types do not have to be deskolemized.
			gen_replay(node, proof, info)
		case Lib.Right[AST.Ty, AST.Term]:
			tm = term.Val
		}

	case Lib.None[Lib.Either[AST.Ty, AST.Term]]:
		// Shortcut: as it doesn't appear in the proof, we don't care about this step
		gen_replay(node, proof, info)
		return
	}

	if tm == nil {
		raise_anomaly("The IProof gives a wrong TermGenerated result")
	}

	var sko_symbol AST.Id
	switch symb := AST.GetSymbol(tm).(type) {
	case Lib.Some[AST.Id]:
		sko_symbol = symb.Val
	case Lib.None[AST.Id]:
		raise_anomaly(fmt.Sprintf("The term %s is not a valid Skolem symbol", tm.ToString()))
	}

	// Step 1: weaken the formulas in which the Skolem symbol appears
	forms_to_weaken := get_forms_in_ctx_with_symbol(info, sko_symbol)
	debug(
		Lib.MkLazy(func() string {
			return fmt.Sprintf(
				"Symbol: %s; formulas to weaken:\n [%s]\n\nResult formula of the delta: %s, context:\n [%s]",
				sko_symbol.ToString(),
				Lib.ListToString(forms_to_weaken, ",\n", ""),
				proof.ResultFormulas().At(0).At(0).ToString(),
				Lib.ListToString(info.ctx, ",\n", ""),
			)
		}),
	)

	// Fast path: if the delta has already been applied in the branch, skip the delta rule
	if Lib.ListMem(proof.ResultFormulas().At(0).At(0), info.ctx) {
		debug(
			Lib.MkLazy(func() string {
				return "Result formula found in the tree, skipping rule..."
			}))
		info.above = below(info.above, proof.AppliedOn())
		deskolemize_proof(node, proof.Children().At(0), info)
		return
	}

	to_replay := Lib.NewList[proof_node]()

	// We must delay the weakening of terms as we first have to remove all the formulas
	// containing a term before weakening it.
	term_delayed_weakening := []Lib.Option[Lib.Either[AST.Ty, AST.Term]]{}
	taken := make(map[int]bool)
	for _, form := range forms_to_weaken.GetSlice() {
		position := info.introduction_of(form, taken)
		taken[position] = true
		introduced := info.form_introduction[position].node
		comes_from := introduced.proof.AppliedOn()
		if Lib.ListMem(comes_from, info.above) {
			to_replay.Append(introduced)
		}
		node = gen_weaken(node, Lib.MkNone[Lib.Either[AST.Ty, AST.Term]](), form)
		if Search.KindOfRule(introduced.proof.RuleApplied()) == Search.KindDelta {
			term_delayed_weakening = append(term_delayed_weakening, introduced.proof.TermGenerated())
		}
	}
	for _, delayed := range term_delayed_weakening {
		node = gen_weaken(node, delayed, AST.MakerTop())
	}

	debug(
		Lib.MkLazy(func() string {
			return fmt.Sprintf(
				"Formulas to replay: %s",
				Lib.ListToString(Lib.ListMap(
					to_replay, func(node proof_node) AST.Form { return node.proof.AppliedOn() },
				), ", ", "[]"),
			)
		}),
	)
	debug_interrupt()

	info.ctx = info.ctx.Filter(func(f AST.Form) bool {
		return !(Lib.ListMem(f, forms_to_weaken))
	})
	kept := []introduction{}
	for i, intro := range info.form_introduction {
		if !taken[i] {
			kept = append(kept, intro)
		}
	}
	info.form_introduction = kept

	// Step 2: apply the Skolemization rule
	infos := gen_apply_rule(node, proof, info, info.above)
	info = infos[0]
	node = node.children.At(0)
	continuing := info.above

	// Step 3: replay only the stuff coming from the same branch, the other children of a replayed rule going on from that rule's branch.
	for _, n := range to_replay.GetSlice() {
		infos := gen_apply_rule(node, n.proof, info, n.above)
		for i, child_proof := range n.proof.Children().GetSlice() {
			if i != n.child {
				deskolemize_proof(node.children.At(i), child_proof, infos[i])
			}
		}
		info = infos[n.child]
		info.above = continuing
		node = node.children.At(n.child)
	}

	deskolemize_proof(node, proof.Children().At(0), info)
}

func get_forms_in_ctx_with_symbol(info proof_info, symb AST.Id) Lib.List[AST.Form] {
	forms_with_term := Lib.NewList[AST.Form]()
	for _, form := range info.ctx.GetSlice() {
		if form.GetSymbols().Contains(symb) {
			forms_with_term.Append(form)
		}
	}
	return forms_with_term
}
