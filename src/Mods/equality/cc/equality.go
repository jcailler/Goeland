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
* Ground congruence closure, tried before rigid basic superposition.
**/

package cc

import (
	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Core"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	equality "github.com/GoelandProver/Goeland/Mods/equality/bse"
	"github.com/GoelandProver/Goeland/Search"
	"github.com/GoelandProver/Goeland/Unif"
)

var debug Glob.Debugger

func InitDebugger() {
	debug = Glob.CreateDebugger("plugin.cc")
}

func Enable() {
	// Congruence closure is only a shortcut for the ground fragment.
	equality.Enable()
	Search.TryEquality = TryEquality
}

// EnableSuperpositionAtReintroduction uses congruence closure in the search and superposition at the reintroduction points.
func EnableSuperpositionAtReintroduction() {
	equality.Enable()
	Search.TryEquality = TryEqualityGroundOnly
	Search.TryEqualityAtReintroduction = equality.TryEqualityAtReintroduction
}

// TryEqualityGroundOnly closes the branch on a ground contradiction and otherwise declines.
func TryEqualityGroundOnly(
	atomics_for_dmt Core.FormAndTermsList,
	st Search.State,
	new_atomics Core.FormAndTermsList,
	father_id uint64,
	cha Search.Communication,
	node_id int,
	original_node_id int,
) bool {
	return closeOnGroundContradiction(
		atomics_for_dmt, st, father_id, cha, node_id, original_node_id)
}

func TryEquality(
	atomics_for_dmt Core.FormAndTermsList,
	st Search.State,
	new_atomics Core.FormAndTermsList,
	father_id uint64,
	cha Search.Communication,
	node_id int,
	original_node_id int,
) bool {
	if closeOnGroundContradiction(
		atomics_for_dmt, st, father_id, cha, node_id, original_node_id) {
		return true
	}

	return equality.TryEquality(
		atomics_for_dmt, st, new_atomics, father_id, cha, node_id, original_node_id,
	)
}

func closeOnGroundContradiction(
	atomics_for_dmt Core.FormAndTermsList,
	st Search.State,
	father_id uint64,
	cha Search.Communication,
	node_id int,
	original_node_id int,
) bool {
	atomics := append(st.GetAtomic(), atomics_for_dmt...).ExtractForms()

	if GroundContradiction(atomics) {
		debug(Lib.MkLazy(func() string { return "Ground contradiction found by congruence closure" }))

		// A ground contradiction closes the branch with no substitution.
		Search.UsedSearch.ManageClosureRule(
			father_id,
			&st,
			cha,
			Lib.NewList[Lib.List[Unif.MixedSubstitution]](),
			Core.MakeFormAndTerm(AST.EmptyPredEq, Lib.NewList[AST.Term]()),
			node_id,
			original_node_id,
		)
		return true
	}

	return false
}
