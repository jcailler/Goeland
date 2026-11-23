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
* This file provides a rocq output for Goeland's proofs.
**/

package rocq

import (
	"fmt"
	"strings"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Glob"
	"github.com/GoelandProver/Goeland/Lib"
	"github.com/GoelandProver/Goeland/Mods/desko"
	"github.com/GoelandProver/Goeland/Search"
	"github.com/GoelandProver/Goeland/Unif"
)

var contextEnabled bool = false
var label string = "rocq"
var raise_anomaly = func(msg string) { Glob.Anomaly(label, msg) }
var debug Glob.Debugger

var RocqOutputProofStruct = &Search.OutputProofStruct{
	ProofOutput: MakeRocqOutput,
	Name:        "Rocq",
	Extension:   ".v",
}

// ----------------------------------------------------------------------------
// Plugin initialisation and main function to call.

func Init() {
	debug = Glob.CreateDebugger("rocq")
}

func MakeRocqOutput(prf Search.IProof, meta Lib.List[AST.Meta], subst Unif.Substitutions) string {
	// Setup Rocq printer
	connectives := RocqPrinterConnectives()
	printer := AST.Printer{PrinterAction: RocqPrinterAction(), PrinterConnective: &connectives}
	AST.SetPrinter(printer)

	// Transform tableaux's proof in GS3 proof
	return MakeRocqProof(desko.MakeDeskolemizedProof(prf), meta)
}

func RocqPrinterConnectives() AST.PrinterConnective {
	return AST.MkPrinterConnective(
		"RocqPrinterConnective",
		map[AST.Connective]string{
			AST.ConnAll: "forall",
			AST.ConnEx:  "exists",
			AST.ConnAnd: " /\\ ",
			AST.ConnOr:  " \\/ ",
			AST.ConnImp: "->",
			AST.ConnEqu: "<->",
			AST.ConnTop: "True",
			AST.ConnBot: "False",

			AST.ConnPi:  "forall",
			AST.ConnMap: "->",

			AST.SepVarsForm:   ", ",
			AST.SepTyArgs:     ", ",
			AST.SepArgsTyArgs: ", ",
			AST.SepTyVars:     " ",
			AST.SepVarTy:      "",

			AST.SurQuantStart: "",
			AST.SurQuantEnd:   "",
		},
	)
}

func RocqPrinterAction() AST.PrinterAction {
	connectives := RocqPrinterConnectives()

	sanitize_type := func(ty_str string) string {
		replace := map[string]string{
			"$i":     "goeland_U",
			"$o":     "Prop",
			"$tType": "Type",
			// FIXME: define a replacement for every defined stuff
		}
		for k, v := range replace {
			ty_str = strings.ReplaceAll(ty_str, k, v)
		}
		return ty_str
	}
	rocq_action := AST.MkPrinterAction(
		AST.PrinterIdentity,
		func(i AST.Id) string { return rocqIdent(i.GetName()) },
		AST.PrinterIdentity2[int],
		func(metaName string, index int) string { return fmt.Sprintf("%s_%d", metaName, index) },
		func(name string) string { return sanitize_type(rocqIdent(name)) },
		func(typed_var Lib.Pair[string, AST.Ty]) string {
			return fmt.Sprintf("(%s : %s)", typed_var.Fst, sanitize_type(typed_var.Snd.ToString()))
		},
		connectives.DefaultOnFunctionalArgs,
	)
	rocq_action = rocq_action.Compose(AST.SanitizerAction(connectives, []string{"@"}))
	return rocq_action.Compose(AST.RemoveSuperfluousParenthesesAction(connectives))
}

var MakeRocqProof = func(proof Search.IProof, meta Lib.List[AST.Meta]) string {
	contextString := makeContextIfNeeded(proof.AppliedOn(), meta)
	proofString := makeRocqProofFromIProof(proof)
	return contextString + "\n" + proofString
}

// Context flag utility function
func GetContextEnabled() bool {
	return contextEnabled
}

// Context flag utility function
func SetContextEnabled(ce bool) {
	contextEnabled = true
}

// A kept name never starts with escapedPrefix, which is escaped too, so two symbols never print the same.
const escapedPrefix = "Q_"

var rocqKeywords = map[string]bool{
	"as": true, "at": true, "cofix": true, "else": true, "end": true,
	"exists": true, "exists2": true, "fix": true, "for": true, "forall": true,
	"fun": true, "if": true, "IF": true, "in": true, "let": true, "match": true,
	"mod": true, "return": true, "then": true, "using": true, "where": true,
	"with": true, "Prop": true, "SProp": true, "Set": true, "Type": true,
	"True": true, "False": true, "Axiom": true, "CoFixpoint": true,
	"Definition": true, "Fixpoint": true, "Hypothesis": true, "Parameter": true,
	"Theorem": true, "Variable": true,
}

/* rocqIdent writes a TPTP symbol that is not a Rocq identifier, or is a keyword, as escapedPrefix and its letters and digits, every other character as _hex_. */
func rocqIdent(name string) string {
	// Equality and the TPTP natives ($true, $i, ...) are handled by the printer itself.
	if name == "=" || strings.HasPrefix(name, "$") {
		return name
	}
	if isRocqIdent(name) && !rocqKeywords[name] && !strings.HasPrefix(name, escapedPrefix) {
		return name
	}
	var b strings.Builder
	b.WriteString(escapedPrefix)
	for _, r := range name {
		if r < 128 && (r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9') {
			b.WriteRune(r)
		} else {
			fmt.Fprintf(&b, "_%x_", r)
		}
	}
	return b.String()
}

func isRocqIdent(name string) bool {
	if name == "" {
		return false
	}
	for i, r := range name {
		switch {
		// '@' (Skolem symbols) is turned into '_' by the sanitizer, as before.
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r == '_', r == '@':
		case i > 0 && (r >= '0' && r <= '9' || r == '\''):
		default:
			return false
		}
	}
	return true
}
