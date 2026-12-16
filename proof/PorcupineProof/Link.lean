/-
`lift` and `unlift`: the four pointer stores that take a call and its return out
of the linked list, and put them back.

The nodes written through are distinct. `match.next` may be nil, which is the
node at the end of the list; the store into it is skipped.
-/
module

public import PorcupineProof.ListWp
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- The nodes `lift` writes through, all distinct, with `match.next` nil. -/
abbrev lift_end.spec : Prop :=
  ∀ (entry prev next match_ mprev : Loc) (ve vp vn vm vmp : node),
    ve.prev' = prev → ve.next' = next → ve.match' = match_ →
    vm.prev' = mprev → vm.next' = null →
    entry ≠ prev → entry ≠ next → entry ≠ match_ → entry ≠ mprev →
    prev ≠ next → prev ≠ match_ → prev ≠ mprev →
    next ≠ match_ → next ≠ mprev → match_ ≠ mprev →
    {{ (entry ↦ ve ∗ prev ↦ vp ∗ next ↦ vn ∗ match_ ↦ vm ∗ mprev ↦ vmp : IProp GF) }}
      (App (Val (@! lift)) (Val #entry))
    {{ RET #();
        entry ↦ ve ∗
        prev ↦ ({ vp with next' := next } : node) ∗
        next ↦ ({ vn with prev' := prev } : node) ∗
        match_ ↦ vm ∗
        mprev ↦ ({ vmp with next' := null } : node) }}

/-- Loading `node.next` when the address is the field instruction. `lift` writes
this field; its generated body takes the address through a local, which the
automation does not step. -/
theorem load_next_field (l : Loc) (v : node) :
    {{ (l ↦ v : IProp GF) }}
      (Let "a"
        (App (Val (GoInstruction (GoLoad (go.GoType.PointerType node.ty))))
          (App (Val (GoInstruction (StructFieldRef node.ty go!"next"))) (Val #l)))
        (Var "a"))
    {{ RET #v.next'; l ↦ v }} := by
  iintro %Φ Hl HΦ
  wp_auto
  iapply HΦ $$ Hl

/-- The same stores when `match.next` is a further distinct node. -/
abbrev lift_mid.spec : Prop :=
  ∀ (entry prev next match_ mprev mnext : Loc) (ve vp vn vm vmp vmn : node),
    ve.prev' = prev → ve.next' = next → ve.match' = match_ →
    vm.prev' = mprev → vm.next' = mnext → mnext ≠ null →
    entry ≠ prev → entry ≠ next → entry ≠ match_ → entry ≠ mprev → entry ≠ mnext →
    prev ≠ next → prev ≠ match_ → prev ≠ mprev → prev ≠ mnext →
    next ≠ match_ → next ≠ mprev → next ≠ mnext →
    match_ ≠ mprev → match_ ≠ mnext → mprev ≠ mnext →
    {{ (entry ↦ ve ∗ prev ↦ vp ∗ next ↦ vn ∗ match_ ↦ vm ∗ mprev ↦ vmp ∗
        mnext ↦ vmn : IProp GF) }}
      (App (Val (@! lift)) (Val #entry))
    {{ RET #();
        entry ↦ ve ∗
        prev ↦ ({ vp with next' := next } : node) ∗
        next ↦ ({ vn with prev' := prev } : node) ∗
        match_ ↦ vm ∗
        mprev ↦ ({ vmp with next' := mnext } : node) ∗
        mnext ↦ ({ vmn with prev' := mprev } : node) }}

/-- `unlift` with `match.next` nil. -/
abbrev unlift_end.spec : Prop :=
  ∀ (entry prev next match_ mprev : Loc) (ve vp vn vm vmp : node),
    ve.prev' = prev → ve.next' = next → ve.match' = match_ →
    vm.prev' = mprev → vm.next' = null →
    entry ≠ prev → entry ≠ next → entry ≠ match_ → entry ≠ mprev →
    prev ≠ next → prev ≠ match_ → prev ≠ mprev →
    next ≠ match_ → next ≠ mprev → match_ ≠ mprev →
    {{ (entry ↦ ve ∗ prev ↦ vp ∗ next ↦ vn ∗ match_ ↦ vm ∗ mprev ↦ vmp : IProp GF) }}
      (App (Val (@! unlift)) (Val #entry))
    {{ RET #();
        entry ↦ ve ∗
        prev ↦ ({ vp with next' := entry } : node) ∗
        next ↦ ({ vn with prev' := entry } : node) ∗
        match_ ↦ vm ∗
        mprev ↦ ({ vmp with next' := match_ } : node) }}

/-- `unlift` when `match.next` is a further distinct node. -/
abbrev unlift_mid.spec : Prop :=
  ∀ (entry prev next match_ mprev mnext : Loc) (ve vp vn vm vmp vmn : node),
    ve.prev' = prev → ve.next' = next → ve.match' = match_ →
    vm.prev' = mprev → vm.next' = mnext → mnext ≠ null →
    entry ≠ prev → entry ≠ next → entry ≠ match_ → entry ≠ mprev → entry ≠ mnext →
    prev ≠ next → prev ≠ match_ → prev ≠ mprev → prev ≠ mnext →
    next ≠ match_ → next ≠ mprev → next ≠ mnext →
    match_ ≠ mprev → match_ ≠ mnext → mprev ≠ mnext →
    {{ (entry ↦ ve ∗ prev ↦ vp ∗ next ↦ vn ∗ match_ ↦ vm ∗ mprev ↦ vmp ∗
        mnext ↦ vmn : IProp GF) }}
      (App (Val (@! unlift)) (Val #entry))
    {{ RET #();
        entry ↦ ve ∗
        prev ↦ ({ vp with next' := entry } : node) ∗
        next ↦ ({ vn with prev' := entry } : node) ∗
        match_ ↦ vm ∗
        mprev ↦ ({ vmp with next' := match_ } : node) ∗
        mnext ↦ ({ vmn with prev' := match_ } : node) }}

end wp
end github_com.anishathalye.porcupine
end Perennial
