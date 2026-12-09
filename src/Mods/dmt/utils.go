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
* This file implements some useful functions for the plugin.
**/

package dmt

import (
	"fmt"
	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
)

func isEquality(pred AST.Pred) bool {
	return pred.GetID().Equals(AST.Id_eq)
}

func predFromNegatedAtom(f AST.Form) AST.Pred {
	return f.(AST.Not).GetForm().(AST.Pred)
}

func selectFromPolarity[T any](polarity bool, positive, negative T) T {
	if polarity {
		return positive
	}
	return negative
}

// The metavariables of a rule become reserved ones, numbered in order of appearance in its pattern.
func renameRuleMetas(pattern, cons AST.Form) (AST.Form, AST.Form) {
	renamed := map[int]bool{}
	for _, meta := range pattern.(AST.Pred).GetMetaList().GetSlice() {
		if !renamed[meta.GetIndex()] {
			reserved := reservedMeta(len(renamed), meta.GetTy())
			renamed[meta.GetIndex()] = true
			pattern = pattern.ReplaceMetaByTerm(meta, reserved)
			cons = cons.ReplaceMetaByTerm(meta, reserved)
		}
	}
	return pattern, cons
}

func reservedMeta(rank int, ty AST.Ty) AST.Meta {
	key := fmt.Sprintf("%d %s", rank, ty.ToString())
	if _, ok := reservedMetas[key]; !ok {
		reservedMetas[key] = AST.MakerMeta(fmt.Sprintf("_V%d", rank), -1, ty)
	}
	return reservedMetas[key]
}

func rewriteMapInsertion(polarity bool, pattern AST.Form, val AST.Form) {
	rules := selectFromPolarity(polarity, &positiveRewrite, &negativeRewrite)

	// The axiom is registered right after its rules: its rank is the current length.
	rules.Append(Lib.MkPair(pattern, Lib.MkPair(val, registeredAxioms.Len())))
}
