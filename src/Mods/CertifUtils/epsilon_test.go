package CertifUtils

import (
	"testing"

	"github.com/GoelandProver/Goeland/AST"
	"github.com/GoelandProver/Goeland/Lib"
)

// A Skolem term the proof clears prints the default term, as before its introduction.
func TestAClearedSkolemTermIsForgotten(t *testing.T) {
	AST.Init()

	sk := AST.MakerFun(AST.MakerId("skolem_Z6_130"), Lib.NewList[AST.Ty](), Lib.NewList[AST.Term]())
	term := Lib.MkRight[AST.Ty, AST.Term](AST.Term(sk))
	eps := EmptyEpsilon(
		Lib.EmptySet[AST.Term](),
		func(t AST.Term) AST.Term { return t },
		func(t AST.Ty) AST.Ty { return t },
		func(Lib.Either[AST.Ty, AST.Term]) string { return "" },
	)

	eps.Generate(Lib.MkSome(term))
	// A replayed delta introduces the term a second time.
	eps.Generate(Lib.MkSome(term))
	if got := eps.Instantiate("I", "I", Lib.MkSome(term)); got != "skolem_Z6_130" {
		t.Fatalf("the introduced term prints %q, want its name", got)
	}

	eps.Forget(term)
	if eps.Introduced(term) {
		t.Errorf("the cleared term is still introduced")
	}
	if got := eps.Instantiate("I", "I", Lib.MkSome(term)); got != "I" {
		t.Errorf("the cleared term prints %q, want the default I", got)
	}
}
