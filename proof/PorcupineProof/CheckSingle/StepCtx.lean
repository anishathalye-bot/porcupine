/-
`StepContext` as a Hoare triple for the caller's model.

A `true` result is a real step of `M`. A `false` result is a refusal.
The model's Go is not verified. This file does not import `CheckSingle`, so the
call-branch lemma can use the triple and `CheckSingle` can import that lemma.
-/
module

public import PorcupineProof.Theory.Linearizability
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Theory

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `StepContext(ctx, state, input, output)`. A `true` result is a real step of `M`
(`M.step s a = some _`); a `false` result is a refusal (`none`). The model's Go is not verified. -/
abbrev stepCtxCall (rep : GoInterface → σ → IProp GF) (M : SeqModel σ α) (f : GoFunc) : IProp GF :=
  iprop(∀ (c st inp out : GoInterface) (s : σ) (a : α),
    {{ (rep st s : IProp GF) }}
      (App (App (App (App (Val #f) (Val #c)) (Val #st)) (Val #inp)) (Val #out))
    {{ (ok : Bool) (st' : GoInterface), RET (PairV #ok #st');
        rep st s ∗
          ((⌜ok = true⌝ ∗ ∃ s', rep st' s' ∗ ⌜M.step s a = some s'⌝) ∨
            (⌜ok = false⌝ ∗ ⌜M.step s a = none⌝)) }})

instance stepCtxCall_persistent (rep : GoInterface → σ → IProp GF) (M : SeqModel σ α) (f : GoFunc) :
    Persistent (stepCtxCall rep M f) := by
  unfold stepCtxCall
  infer_instance

end wp
end github_com.anishathalye.porcupine
end Perennial
