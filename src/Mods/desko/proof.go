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

/* proof_info holds the context, the rule that introduced each of its formulas at the same position, and above, the branch of the original proof down to the current node, searched with Equals. */
type proof_info struct {
	ctx               Lib.List[AST.Form]
	form_introduction []proof_node
	above             Lib.List[AST.Form]
	// The Skolem terms the deltas of the current path introduced and no
	// weakening cleared since: they are still in the environment of the proof.
	terms Lib.List[AST.Term]
}

/* without gives terms without any occurrence of term. */
func without(terms Lib.List[AST.Term], term AST.Term) Lib.List[AST.Term] {
	return terms.Filter(func(t AST.Term) bool { return !t.Equals(term) })
}

/* generated_term gives the Skolem term of a delta rule, if it has one. */
func generated_term(term Lib.Option[Lib.Either[AST.Ty, AST.Term]]) (AST.Term, bool) {
	if some, ok := term.(Lib.Some[Lib.Either[AST.Ty, AST.Term]]); ok {
		if right, ok := some.Val.(Lib.Right[AST.Ty, AST.Term]); ok {
			return right.Val, true
		}
	}
	return nil, false
}

/* below gives a fresh branch for the children of a rule applied on form, which siblings never share. */
func below(above Lib.List[AST.Form], form AST.Form) Lib.List[AST.Form] {
	branch := above.Clone()
	branch.Append(form)
	return branch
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
		form_introduction: []proof_node{},
		above:             Lib.NewList[AST.Form](),
		terms:             Lib.NewList[AST.Term](),
	}
}

func copy_proof_info(info proof_info) proof_info {
	intros := make([]proof_node, len(info.form_introduction))
	copy(intros, info.form_introduction)
	return proof_info{
		ctx:               Lib.ListCpy(info.ctx),
		form_introduction: intros,
		above:             info.above,
		terms:             info.terms.Clone(),
	}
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
		if Search.KindOfRule(proof.RuleApplied()) == Search.KindDelta {
			if term, ok := generated_term(proof.TermGenerated()); ok {
				child_info.terms.Append(term)
			}
		}
		child_info.ctx.Append(node.formsGenerated.At(i).GetSlice()...)
		for range node.formsGenerated.At(i).GetSlice() {
			child_info.form_introduction = append(
				child_info.form_introduction,
				proof_node{proof: proof, child: i, above: above},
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
	kept := []proof_node{}
	for i, form := range info.ctx.GetSlice() {
		introduced := info.form_introduction[i]
		if form.GetSymbols().Contains(sko_symbol) {
			comes_from := introduced.proof.AppliedOn()
			if Lib.ListMem(comes_from, info.above) {
				to_replay.Append(introduced)
			}
			node = gen_weaken(node, Lib.MkNone[Lib.Either[AST.Ty, AST.Term]](), form)
			if Search.KindOfRule(introduced.proof.RuleApplied()) == Search.KindDelta {
				term_delayed_weakening = append(term_delayed_weakening, introduced.proof.TermGenerated())
			}
		} else {
			kept = append(kept, introduced)
		}
	}
	for _, delayed := range term_delayed_weakening {
		node = gen_weaken(node, delayed, AST.MakerTop())
		if term, ok := generated_term(delayed); ok {
			info.terms = without(info.terms, term)
		}
	}
	// An earlier delta of this path may have introduced the term, which goes first, every formula mentioning its symbol having just been weakened.
	if term, ok := generated_term(proof.TermGenerated()); ok && Lib.ListMem(term, info.terms) {
		node = gen_weaken(node, proof.TermGenerated(), AST.MakerTop())
		info.terms = without(info.terms, term)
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
				child_node, child_info := weaken_off_branch(node.children.At(i), child_proof, infos[i], i)
				deskolemize_proof(child_node, child_proof, child_info)
			}
		}
		info = infos[n.child]
		info.above = continuing
		node = node.children.At(n.child)
	}

	deskolemize_proof(node, proof.Children().At(0), info)
}

/* weaken_off_branch is Rule 2 of the deskolemization strategy (Rosain et al., LPAR 2024, Sec. 5): the child a replayed beta does not follow drops the non-exclusive formulas not naturally present on its branch. */
func weaken_off_branch(
	node *GS3Sequent,
	subtree Search.IProof,
	info proof_info,
	child int,
) (*GS3Sequent, proof_info) {
	later := delta_symbols(subtree, Lib.NewList[AST.Id]())
	if later.Empty() {
		return node, info
	}
	mentions_later := func(form AST.Form) bool {
		return later.Any(func(symbol AST.Id) bool { return form.GetSymbols().Contains(symbol) })
	}
	// A result of the replayed beta itself is natural only on the child it was given to.
	natural := func(introduced proof_node) bool {
		depth := introduced.above.Len()
		return depth < info.above.Len() && introduced.proof.AppliedOn().Equals(info.above.At(depth)) &&
			(depth < info.above.Len()-1 || introduced.child == child)
	}

	kept := Lib.NewList[AST.Form]()
	kept_introductions := []proof_node{}
	to_weaken := Lib.NewList[AST.Form]()
	cleared := []proof_node{}
	for i, form := range info.ctx.GetSlice() {
		introduced := info.form_introduction[i]
		if natural(introduced) || !mentions_later(form) || is_exclusive_delta_result(form, introduced, later) {
			kept.Append(form)
			kept_introductions = append(kept_introductions, introduced)
		} else {
			to_weaken.Append(form)
			symbol, ok := term_symbol(introduced.proof.TermGenerated())
			if Search.KindOfRule(introduced.proof.RuleApplied()) == Search.KindDelta && ok && Lib.ListMem(symbol, later) {
				cleared = append(cleared, introduced)
			}
		}
	}
	if to_weaken.Empty() {
		return node, info
	}

	debug(Lib.MkLazy(func() string {
		return fmt.Sprintf(
			"Rule 2, off the delta's branch: weaken [%s]",
			Lib.ListToString(to_weaken, ", ", ""))
	}))

	for _, form := range to_weaken.GetSlice() {
		node = gen_weaken(node, Lib.MkNone[Lib.Either[AST.Ty, AST.Term]](), form)
	}
	for _, delta := range cleared {
		symbol, _ := term_symbol(delta.proof.TermGenerated())
		if !kept.Any(func(form AST.Form) bool { return form.GetSymbols().Contains(symbol) }) {
			node = gen_weaken(node, delta.proof.TermGenerated(), AST.MakerTop())
			term, _ := generated_term(delta.proof.TermGenerated())
			info.terms = without(info.terms, term)
		}
	}

	info.ctx = kept
	info.form_introduction = kept_introductions
	return node, info
}

/* is_exclusive_delta_result tells a delta result whose formula mentions no symbol of later but the head of its term, and whose term's arguments mention none: c excludes c, f(c) does not exclude c. */
func is_exclusive_delta_result(form AST.Form, introduced proof_node, later Lib.List[AST.Id]) bool {
	symbol, ok := term_symbol(introduced.proof.TermGenerated())
	if Search.KindOfRule(introduced.proof.RuleApplied()) != Search.KindDelta || !ok {
		return false
	}
	term, _ := generated_term(introduced.proof.TermGenerated())
	args := Lib.NewList[AST.Term]()
	if fun, is_fun := term.(AST.Fun); is_fun {
		args = fun.GetArgs()
	}
	return !later.Any(func(s AST.Id) bool {
		return !s.Equals(symbol) && form.GetSymbols().Contains(s)
	}) && !args.Any(func(arg AST.Term) bool {
		return later.Any(func(s AST.Id) bool { return arg.GetSymbols().Contains(s) })
	})
}

/* term_symbol gives the head symbol of the Skolem term of a delta rule, if it has one. */
func term_symbol(term Lib.Option[Lib.Either[AST.Ty, AST.Term]]) (AST.Id, bool) {
	if tm, ok := generated_term(term); ok {
		if symbol, ok := AST.GetSymbol(tm).(Lib.Some[AST.Id]); ok {
			return symbol.Val, true
		}
	}
	return AST.Id{}, false
}

/* delta_symbols gathers the Skolem symbols the deltas of proof introduce. */
func delta_symbols(proof Search.IProof, acc Lib.List[AST.Id]) Lib.List[AST.Id] {
	if Search.KindOfRule(proof.RuleApplied()) == Search.KindDelta {
		if symbol, ok := term_symbol(proof.TermGenerated()); ok && !Lib.ListMem(symbol, acc) {
			acc.Append(symbol)
		}
	}
	for _, child := range proof.Children().GetSlice() {
		acc = delta_symbols(child, acc)
	}
	return acc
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
