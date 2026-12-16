/-
One call-branch step of `checkSingle`: the current node is a call, so `StepContext`
reads its `match` and both `value` fields and either takes a real step or refuses.

The field loads are the `load_next_field` sequence: read the local, reduce the field
address, then `wp_load`. `stepCtxCall` is the caller's model. The nodes are only
read, so the wand that opened `linked` puts them back, and `Inv` moves by
`inv_push` or `inv_skip`.
-/
module

public import PorcupineProof.CheckSingle.StepCtx
public import PorcupineProof.ListWp
public import PorcupineProof.Theory.Linearizability
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Theory

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- The generated `StepContext` call: load `ctx`, `state`, both `value` fields, and
`model.StepContext`, then call it. `matching` already holds the match pointer. -/
abbrev callBranchExpr (entry_ptr ctx_ptr state_ptr model_ptr matching_ptr : Loc) : Expr :=
  Let "$a0"
    (App (Val (GoInstruction (GoLoad _root_.Perennial.context.Context.ty))) (Val #ctx_ptr))
    (Let "$a1"
      (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Val #state_ptr))
      (Let "$a2"
        (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType []))))
          (App (Val (GoInstruction (StructFieldRef node.ty go!"value")))
            (App (Val (GoInstruction (GoLoad (go.GoType.PointerType node.ty)))) (Val #entry_ptr))))
        (Let "$a3"
          (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType []))))
            (App (Val (GoInstruction (StructFieldRef node.ty go!"value")))
              (App (Val (GoInstruction (GoLoad (go.GoType.PointerType node.ty))))
                (Val #matching_ptr))))
          (App (App (App (App
            (App (Val (GoInstruction (GoLoad (go.GoType.FunctionType
              (go.signature.Signature
                [_root_.Perennial.context.Context.ty, (go.GoType.InterfaceType []),
                  (go.GoType.InterfaceType []), (go.GoType.InterfaceType [])]
                false [go.bool, (go.GoType.InterfaceType [])])))))
              (App (Val (GoInstruction (StructFieldRef Model.ty go!"StepContext")))
                (Val #model_ptr)))
            (Var "$a0")) (Var "$a1")) (Var "$a2")) (Var "$a3")))))

/-- Giving the call node and its match node back restores `linked`. -/
def linkBack (entryLoc matchLoc : Loc) (ve vm : node) (prev : Loc)
    (ns : List (Loc × entry × Loc)) : IProp GF :=
  iprop(entryLoc ↦ ve -∗ matchLoc ↦ vm -∗ linked prev ns)

/-- After the call: the list is back, and `Inv` has been pushed or skipped. -/
def callBranchPost {σ α : Type} (M : SeqModel σ α) (h : List (Op α)) (es : List Entry)
    (rep : GoInterface → σ → IProp GF) (ctx st : GoInterface) (model : Model) (s : σ) (a : α)
    (fs : List (Frame σ)) (p y : Nat) (cache : List ((Nat → Prop) × σ))
    (entry_ptr ctx_ptr state_ptr model_ptr matching_ptr entryLoc matchLoc prev : Loc)
    (ns : List (Loc × entry × Loc))
    (ok : Bool) (st' : GoInterface) : IProp GF :=
  iprop(entry_ptr ↦ entryLoc ∗ linked prev ns ∗ rep st s ∗
    ctx_ptr ↦ ctx ∗ state_ptr ↦ st ∗ model_ptr ↦ model ∗ matching_ptr ↦ matchLoc ∗
    ((⌜ok = true⌝ ∗ ∃ s', rep st' s' ∗
        ⌜M.step s a = some s' ∧
          Inv M h es (⟨y, s, p⟩ :: fs) s' 0
            ((fun i => i ∈ y :: ids fs, s') :: cache)⌝) ∨
      (⌜ok = false⌝ ∗ ⌜M.step s a = none ∧ Inv M h es fs s (p + 1) cache⌝)))

/-- The node at `entry_ptr` is a call (`e.kind' = false`) whose `match` is `matchLoc`.
Load those fields, apply `stepCtxCall`, and restore `linked` and `Inv`.

`linkBack` is the assumption that these two nodes are exactly the ones `linked`
was opened at: giving the unchanged points-tos back restores the list. `a = o.val`
is the operation `stepCtxCall` is instantiated at. -/
theorem checkSingle_call_branch
    {σ α : Type} (M : SeqModel σ α) (h : List (Op α)) (es : List Entry)
    (rep : GoInterface → σ → IProp GF) (model : Model)
    (ctx st : GoInterface) (s : σ) (a : α)
    (fs : List (Frame σ)) (p y : Nat) (cache : List ((Nat → Prop) × σ)) (o : Op α)
    (entry_ptr ctx_ptr state_ptr model_ptr matching_ptr entryLoc matchLoc : Loc)
    (ve vm : node) (e : entry)
    (prev : Loc) (ns : List (Loc × entry × Loc))
    (hcall : e.kind' = false) (hmatch : ve.match' = matchLoc) (hnn : matchLoc ≠ null)
    (hval : ve.value' = e.value')
    (hinv : Inv M h es fs s p cache)
    (hp : (rem es (ids fs))[p]? = some ⟨false, y⟩)
    (ho : h[y]? = some o) (ha : a = o.val) :
    {{ (stepCtxCall rep M model.StepContext' ∗ rep st s ∗
        ctx_ptr ↦ ctx ∗ state_ptr ↦ st ∗ model_ptr ↦ model ∗
        entry_ptr ↦ entryLoc ∗ entryLoc ↦ ve ∗
        matching_ptr ↦ matchLoc ∗ matchLoc ↦ vm ∗
        linkBack entryLoc matchLoc ve vm prev ns : IProp GF) }}
      (callBranchExpr entry_ptr ctx_ptr state_ptr model_ptr matching_ptr)
    {{ (ok : Bool) (st' : GoInterface), RET (PairV #ok #st');
        callBranchPost M h es rep ctx st model s a fs p y cache
          entry_ptr ctx_ptr state_ptr model_ptr matching_ptr entryLoc matchLoc prev ns ok st' }} := by
  have hcall' : e.kind' = false := hcall
  have hnn' : matchLoc ≠ null := hnn
  wp_start as ⟨#Hstep, Hst, Hctx, Hstate, Hmodel, Hep, Hen, Hmatching, Hm, Hback⟩
  clear hcall' hnn'
  unfold callBranchExpr
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hval]
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_apply Hstep $$ %ctx %st %e.value' %vm.value' %s %a [$Hst] as %ok %st' ⟨Hst, Hres⟩
  iunfold linkBack at Hback
  ihave Hlinked : linked prev ns $$ [Hback Hen Hm]
  · ispecialize Hback $$ Hen
    ispecialize Hback $$ Hm
    iexact Hback
  unfold callBranchPost
  iapply HΦ
  iframe Hep
  iframe Hlinked
  iframe Hst
  iframe Hctx
  iframe Hstate
  iframe Hmodel
  iframe Hmatching
  icases Hres with (⟨%Hok, %s', Hs', %HstepOk⟩ | ⟨%Hno, %Hnone⟩)
  · ileft
    iframe Hs'
    ipureintro
    refine ⟨Hok, HstepOk, inv_push hinv hp ho (by simpa [ha] using HstepOk)⟩
  · iright
    ipureintro
    refine ⟨Hno, Hnone, inv_skip hinv hp ?_⟩
    intro o' t' ho' hst'
    exfalso
    have hoeq : o' = o := by
      have hsome : some o' = some o := ho'.symm.trans ho
      injection hsome
    subst hoeq
    rw [← ha] at hst'
    rw [Hnone] at hst'
    cases hst'

end wp
end github_com.anishathalye.porcupine
end Perennial
