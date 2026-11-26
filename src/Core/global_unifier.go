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
package Core

import (
	"fmt"
	"strings"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Unif"
)

type substitutions = Lib.List[Unif.MixedSubstitution]

/*
  - The unifier type is a type that keeps the substitutions that close the whole subtree.
    It is stored in localUnifiers.
    The goal of this object is to simply export two functions:
  - a function to add the local substitutions that close a subtree
  - a function to prune the substitutions when a constraint is given
    The management of everything else falls inside the object's reach.
    As such, the current implementation does the following:
  - it stores the metavariables that exist in at least one substitution.
  - it stores the terms that exist in at least one substitution.
  - the local unifiers is a list of substitutions, where each substitution
    is a list of pairs of integers, representing the index of the (meta, term)
    in the local meta list and term list.
    *
*/
type Unifier struct {
	localUnifiers []Glob.Pair[substitutions, []substitutions]
}

/** Public exposed maker function and object's methods **/

func MakeUnifier() Unifier {
	return Unifier{localUnifiers: []Glob.Pair[substitutions, []substitutions]{}}
}

/* MergeUnifierList merges the unifiers of a node's children, whose groups first forget the metas no one outside a subtree sees. */
func MergeUnifierList(ls []Unifier, known Lib.Set[AST.Meta]) Unifier {
	if !Glob.GetProof() {
		return MakeUnifier()
	}
	ls = pruneLocalMetas(ls, known)
	unifier := ls[0]
	for i := 1; i < len(ls); i++ {
		unifier.Merge(ls[i])
	}
	return unifier
}

func pruneLocalMetas(ls []Unifier, known Lib.Set[AST.Meta]) []Unifier {
	keys := make([]Lib.Set[AST.Meta], len(ls))
	inValues := Lib.EmptySet[AST.Meta]()
	for i, u := range ls {
		keys[i] = Lib.EmptySet[AST.Meta]()
		for _, p := range u.localUnifiers {
			for _, binding := range p.Fst.GetSlice() {
				switch s := binding.Substitution().(type) {
				case Lib.Some[Unif.Substitution]:
					key, value := s.Val.Get()
					keys[i] = keys[i].Add(key)
					inValues = inValues.Union(value.GetMetas())
				}
			}
		}
	}

	isLocalTo := func(i int, meta AST.Meta) bool {
		if known.Contains(meta) || inValues.Contains(meta) {
			return false
		}
		for j := range ls {
			if j != i && keys[j].Contains(meta) {
				return false
			}
		}
		return true
	}

	res := make([]Unifier, len(ls))
	for i, u := range ls {
		groups := []Glob.Pair[substitutions, []substitutions]{}
		for _, p := range u.localUnifiers {
			key := Lib.NewList[Unif.MixedSubstitution]()
			for _, binding := range p.Fst.GetSlice() {
				if s, ok := binding.Substitution().(Lib.Some[Unif.Substitution]); !ok || !isLocalTo(i, s.Val.Key()) {
					key.Append(binding)
				}
			}
			groups = appendNewUnifiersIfNeeded(groups, key, p.Snd)
		}
		res[i] = Unifier{localUnifiers: groups}
	}
	return res
}

/** Adds the given substitutions to the unifiers if it matches */
func (u *Unifier) AddSubstitutions(cleanedSubst, actualSubst substitutions) {
	if !Glob.GetProof() {
		return
	}
	found := false
	for i, p := range u.localUnifiers {
		if Lib.ListEquals(p.Fst, cleanedSubst) {
			if len(p.Snd) == 0 {
				u.localUnifiers[i].Snd = []substitutions{actualSubst}
			}
			found = true
		}
	}
	if !found {
		u.localUnifiers = append(u.localUnifiers, Glob.MakePair(cleanedSubst, []substitutions{actualSubst}))
	}
}

func (u *Unifier) PruneUncompatibleSubstitutions(subst substitutions) {
	if !Glob.GetProof() {
		return
	}
	res := make([]Glob.Pair[substitutions, []substitutions], 0)
	for _, p := range u.localUnifiers {
		_, succeeded := Unif.MergeMixedSubstitutions(subst, p.Fst)
		if succeeded {
			res = append(res, p)
		}
	}
	u.localUnifiers = res
}

/* KeepClosingsOf keeps the groups of the closing the father picked, those binding the metavariables it sees as subst does, or else the groups compatible with subst. */
func (u *Unifier) KeepClosingsOf(subst substitutions, mm Lib.Set[AST.Meta]) {
	if !Glob.GetProof() {
		return
	}
	visible := mm.Union(GetMetaFromSubst(subst))
	res := make([]Glob.Pair[substitutions, []substitutions], 0)
	for _, p := range u.localUnifiers {
		if sameBindingsOn(p.Fst, subst, visible) {
			res = append(res, p)
		}
	}
	if len(res) > 0 {
		u.localUnifiers = res
		return
	}
	u.PruneUncompatibleSubstitutions(subst)
}

/* sameBindingsOn tells whether two substitutions bind the metavariables of visible to the same terms. */
func sameBindingsOn(a, b substitutions, visible Lib.Set[AST.Meta]) bool {
	onVisible := func(binding Unif.MixedSubstitution) bool {
		sub, ok := binding.Substitution().(Lib.Some[Unif.Substitution])
		return ok && visible.Contains(sub.Val.Key())
	}
	ra, rb := a.Filter(onVisible), b.Filter(onVisible)
	return ra.Len() == rb.Len() && !ra.Any(func(x Unif.MixedSubstitution) bool { return !Lib.ListMem(x, rb) })
}

func (u Unifier) IsEmpty() bool {
	return len(u.localUnifiers) == 0
}

func (u Unifier) ToString() string {
	str := "object Unifier{"
	for _, unifier := range u.localUnifiers {
		str += fmt.Sprintf(
			"[ %s ] --> [ %s ]",
			Lib.ListToString(unifier.Fst, ", ", ""),
			strings.Join(Glob.MapTo(
				unifier.Snd,
				func(_ int, el substitutions) string {
					return Lib.ListToString(el, ", ", "")
				}),
				" ; ",
			),
		)
	}
	str += "}"
	return str
}

/** Returns a global unifier: MGU of all the unifiers found */
func (u Unifier) GetUnifier() substitutions {
	if !Glob.GetProof() || len(u.localUnifiers) == 0 {
		return Lib.NewList[Unif.MixedSubstitution]()
	}
	debug(Lib.MkLazy(func() string { return u.ToString() }))
	if len(u.localUnifiers) > 0 && len(u.localUnifiers[0].Snd) > 0 {
		return u.localUnifiers[0].Snd[0]
	}
	return Lib.NewList[Unif.MixedSubstitution]()
}

func (u Unifier) Copy() Unifier {
	if !Glob.GetProof() {
		return MakeUnifier()
	}
	newLocalUnifier := make([]Glob.Pair[substitutions, []substitutions], len(u.localUnifiers))
	for i, unif := range u.localUnifiers {
		copy := []substitutions{}
		for _, subst := range unif.Snd {
			copy = append(copy, Lib.ListCpy(subst))
		}
		newLocalUnifier[i] = Glob.MakePair(Lib.ListCpy(unif.Fst), copy)
	}
	return Unifier{
		localUnifiers: newLocalUnifier,
	}
}

func (u *Unifier) Merge(other Unifier) {
	if !Glob.GetProof() {
		return
	}

	debug(
		Lib.MkLazy(func() string { return fmt.Sprintf("Current: %s, to merge: %s", u.ToString(), other.ToString()) }),
	)

	newUnifiers := []Glob.Pair[substitutions, []substitutions]{}

	if len(u.localUnifiers) == 0 || len(other.localUnifiers) == 0 {
		if len(u.localUnifiers) == 0 {
			u.localUnifiers = other.localUnifiers
		}
		return
	}

	for _, locUnif := range u.localUnifiers {
		for _, unifier := range other.localUnifiers {
			newUnifs := []substitutions{}
			res, succeeded := Unif.MergeMixedSubstitutions(unifier.Fst, locUnif.Fst)
			if succeeded {
				for _, subst := range locUnif.Snd {
					for _, s := range unifier.Snd {
						merge, success := Unif.MergeMixedSubstitutions(subst, s)
						if success {
							newUnifs = append(newUnifs, merge)
						}
					}
				}
				newUnifiers = appendNewUnifiersIfNeeded(newUnifiers, res, newUnifs)
			}
		}
	}
	u.localUnifiers = newUnifiers
	debug(Lib.MkLazy(func() string { return fmt.Sprintf("After: %s", u.ToString()) }))
}

/* A group keeps a single full substitution: those sharing a key differ only on metas the subtree hides. */
func appendNewUnifiersIfNeeded(unifiers []Glob.Pair[substitutions, []substitutions], res substitutions, newUnifs []substitutions) []Glob.Pair[substitutions, []substitutions] {
	if len(newUnifs) > 1 {
		newUnifs = newUnifs[:1]
	}
	for i, unif := range unifiers {
		if Lib.ListEquals(unif.Fst, res) {
			if len(unif.Snd) == 0 {
				unifiers[i].Snd = newUnifs
			}
			return unifiers
		}
	}
	unifiers = append(unifiers, Glob.MakePair(res, newUnifs))
	return unifiers
}
