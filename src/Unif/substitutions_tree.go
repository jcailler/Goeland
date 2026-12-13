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
* This file contains the functions needed to subtitute all the meta-variables of a subtitution map.
**/

package Unif

import (
	"fmt"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
)

/* Takes each meta of the formula, matches the index to the metas, and add everything to subst */
/*
* Subs : (int, term) : (index in tree, term in formula)
* MetaToSubs : (meta, term) : meta in formula, term in tree
* Merge both of them
**/
func computeSubstitutions(subs []SubstPair, metasToSubs Substitutions, form AST.Form) Substitutions {
	debug(
		Lib.MkLazy(func() string {
			return fmt.Sprintf(
				"Compute substitution : %v and %v",
				SubstPairListToString(subs), metasToSubs.ToString())
		}),
	)
	metasFromTreeForm := Lib.NewList[AST.Meta]()
	treeSubs := Substitutions{}

	// Retrieve all the meta of from the tree formula
	switch typedForm := form.(type) {
	case AST.Pred:
		trms := getFunctionalArguments(typedForm.GetTyArgs(), typedForm.GetArgs())
		for _, trm := range trms.GetSlice() {
			metasFromTreeForm.Append(trm.GetMetaList().GetSlice()...)
		}
	case TermForm:
		metasFromTreeForm.Append(typedForm.GetTerm().GetMetaList().GetSlice()...)
	default:
		return Failure()
	}

	//  Transform subst tree into a real substitution
	for _, value := range subs {
		currentMeta := metasFromTreeForm.At(value.GetIndex())
		currentValue := value.GetTerm()
		debug(
			Lib.MkLazy(func() string {
				return fmt.Sprintf(
					"Iterate on subst : %v and  %v",
					currentMeta.ToString(),
					currentValue.ToString())
			}),
		)

		if !currentMeta.Equals(currentValue) {
			// The tree and the atom can share metavariables, so a binding follows those already made.
			if !unifyInto(currentMeta, currentValue, &treeSubs) {
				return Failure()
			}
			// Si current_meta a déjà une association dans metas
			metaGet, index := metasToSubs.Get(currentMeta)
			if HasSubst(metasToSubs, currentMeta) && (index != -1) && !currentValue.Equals(metaGet) {
				// On cherche a unifier les deux valeurs
				new_unif := AddUnification(currentValue.Copy(), metaGet.Copy(), treeSubs.Copy())
				if new_unif.Equals(Failure()) {
					return Failure()
				} else {
					treeSubs = new_unif
					metasToSubs.Remove(index) // Remove from meta
				}
			}
		}
	}

	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("before meta : %v", metasToSubs.ToString()) }),
	)
	// Metas_subst eliminate
	EliminateMeta(&metasToSubs)
	Eliminate(&metasToSubs)
	if metasToSubs.Equals(Failure()) {
		return Failure()
	}
	debug(Lib.MkLazy(func() string { return fmt.Sprintf("After meta : %v", metasToSubs.ToString()) }))

	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("before tree_subst : %v", treeSubs.ToString()) }),
	)
	// Tree subst elminate
	EliminateMeta(&treeSubs)
	Eliminate(&treeSubs)
	if treeSubs.Equals(Failure()) {
		return Failure()
	}
	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("after tree_subst : %v", treeSubs.ToString()) }),
	)

	// Fusion
	res, _ := MergeSubstitutions(metasToSubs, treeSubs)
	if res.Equals(Failure()) {
		return res
	}

	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("after merge : %v", res.ToString()) }),
	)

	EliminateMeta(&res)
	Eliminate(&res)

	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("after eliminate : %v", res.ToString()) }),
	)

	return res
}

/* Call addUnification and returns a status - modify m.meta */
func (m *Machine) trySubstituteMeta(i AST.Term, j AST.Term) Status {
	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("Try substitute : %v and %v", i.ToString(), j.ToString()) }),
	)
	new_meta := AddUnification(i, j, m.meta.Copy())
	if new_meta.Equals(Failure()) {
		return Status(ERROR)
	}
	m.meta = new_meta
	return Status(SUCCESS)
}

/* AddUnification unifies term1 and term2 under subst with Robinson's algorithm, or returns Failure. */
func AddUnification(term1, term2 AST.Term, subst Substitutions) Substitutions {
	s := subst.Copy()
	if !unifyInto(term1, term2, &s) {
		return Failure()
	}
	EliminateMeta(&s)
	Eliminate(&s)
	return s
}

// walk follows the bindings at the top of t; depth stops on a cyclic substitution.
func walk(t AST.Term, s Substitutions, depth int) (AST.Term, int, bool) {
	for t.IsMeta() {
		value, index := s.Get(t.ToMeta())
		if index == -1 || value.Equals(t) {
			return t, depth, true
		}
		depth++
		if depth > len(s) {
			return t, depth, false
		}
		t = value
	}
	return t, depth, true
}

/* occursUnder reports whether m occurs in t once s is applied to t. */
func occursUnder(m AST.Meta, t AST.Term, s Substitutions, depth int) bool {
	t, depth, ok := walk(t, s, depth)
	if !ok {
		return true
	}
	switch x := t.(type) {
	case AST.Meta:
		return x.Equals(m)
	case AST.Fun:
		for _, arg := range x.GetArgs().GetSlice() {
			if occursUnder(m, arg, s, depth) {
				return true
			}
		}
	}
	return false
}

/* unifyInto extends s so that t1 and t2 become equal, binding only unbound metavariables. */
func unifyInto(t1, t2 AST.Term, s *Substitutions) bool {
	a, _, okA := walk(t1, *s, 0)
	b, _, okB := walk(t2, *s, 0)
	if !okA || !okB {
		return false
	}
	switch {
	case a.IsMeta() && b.IsMeta() && a.ToMeta().Equals(b.ToMeta()):
		return true
	case a.IsMeta():
		if occursUnder(a.ToMeta(), b, *s, 0) {
			return false
		}
		s.Set(a.ToMeta(), b)
		return true
	case b.IsMeta():
		if occursUnder(b.ToMeta(), a, *s, 0) {
			return false
		}
		s.Set(b.ToMeta(), a)
		return true
	}
	fa, isFunA := a.(AST.Fun)
	fb, isFunB := b.(AST.Fun)
	if !isFunA || !isFunB {
		return a.Equals(b)
	}
	if !fa.GetID().Equals(fb.GetID()) ||
		!Lib.ListEquals(fa.GetTyArgs(), fb.GetTyArgs()) ||
		fa.GetArgs().Len() != fb.GetArgs().Len() {
		return false
	}
	for i := range fa.GetArgs().GetSlice() {
		if !unifyInto(fa.GetArgs().At(i), fb.GetArgs().At(i), s) {
			return false
		}
	}
	return true
}

/* Merge two valid substitutions */
func MergeSubstitutions(s1, s2 Substitutions) (Substitutions, bool) {
	debug(
		Lib.MkLazy(func() string {
			return fmt.Sprintf(
				"Merge substitution : %v and %v",
				s1.ToString(),
				s2.ToString())
		}),
	)
	res := Substitutions{}
	same_key := false

	if s1.IsEmpty() {
		return s2, false
	}

	if s2.IsEmpty() {
		return s1, false
	}

	for _, subst := range s1 {
		res.Set(subst.Get())
	}

	for _, subst := range s2 {
		s2_k, s2_v := subst.Get()
		if HasSubst(res, s2_k) {
			same_key = true
			res = AddUnification(s2_k.Copy(), s2_v.Copy(), res.Copy())
		} else {
			res.Set(s2_k.ToMeta(), s2_v)
			EliminateMeta(&res)
			Eliminate(&res)
		}

	}
	return res, same_key
}
