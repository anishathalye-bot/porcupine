/-
`lift` and `unlift`: the four pointer stores that take a call and its return out
of the linked list, and put them back.

The nodes written through are distinct. `match.next` may be nil, which is the
node at the end of the list; the store into it is skipped. Each field load is
the `load_next_field` load: read the local, reduce the field address, then
`wp_load` once that node's points-to stands on its own.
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

/-- Loading `node.next` when the address is already the field instruction. -/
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

theorem lift_end.wp_proof : lift_end.spec (GF := GF) (hG := hG) := by
  intro entry prev next match_ mprev ve vp vn vm vmp
    hprev hnext hmatch hmprev hmnext
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨He, Hp, Hn, Hm, Hmp⟩
  wp_pures
  wp_load
  -- `entry.prev.next = entry.next`
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hprev, hnext]
  wp_pures
  wp_store
  wp_pures
  -- `entry.next.prev = entry.prev`
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hprev]
  wp_pures
  wp_load
  rw [hnext]
  wp_pures
  wp_store
  wp_pures
  -- `match := entry.match`
  wp_load
  wp_pures
  wp_load
  rw [hmatch]
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  -- `match.prev.next = match.next`
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmprev]
  wp_pures
  wp_store
  wp_pures
  -- `match.next == nil`
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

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

theorem lift_mid.wp_proof : lift_mid.spec (GF := GF) (hG := hG) := by
  intro entry prev next match_ mprev mnext ve vp vn vm vmp vmn
    hprev hnext hmatch hmprev hmnext hnn
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨He, Hp, Hn, Hm, Hmp, Hmn⟩
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hprev, hnext]
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hprev]
  wp_pures
  wp_load
  rw [hnext]
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmatch]
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmprev]
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  wp_if_destruct
  · exfalso
    exact hnn rfl
  · rw [hmnext, hmprev]
    wp_pures
    wp_store
    wp_pures
    rw [executeVal_unseal]
    dsimp only [executeValDef]
    wp_pures
    iapply HΦ
    iframe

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

theorem unlift_end.wp_proof : unlift_end.spec (GF := GF) (hG := hG) := by
  intro entry prev next match_ mprev ve vp vn vm vmp
    hprev hnext hmatch hmprev hmnext
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨He, Hp, Hn, Hm, Hmp⟩
  wp_pures
  wp_load
  rw [hmatch]
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  -- `match.prev.next = match`
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmprev]
  wp_pures
  wp_store
  wp_pures
  -- `match.next == nil`, then `entry.prev.next = entry` and `entry.next.prev = entry`
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  -- `entry.prev.next = entry`
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hprev]
  wp_pures
  wp_store
  wp_pures
  -- `entry.next.prev = entry`
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hnext]
  wp_pures
  wp_store
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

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

theorem unlift_mid.wp_proof : unlift_mid.spec (GF := GF) (hG := hG) := by
  intro entry prev next match_ mprev mnext ve vp vn vm vmp vmn
    hprev hnext hmatch hmprev hmnext hnn
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨He, Hp, Hn, Hm, Hmp, Hmn⟩
  wp_pures
  wp_load
  rw [hmatch]
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmprev]
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  rw [hmnext]
  wp_pures
  wp_if_destruct
  · exfalso
    exact hnn rfl
  · wp_pures
    rw [hmnext]
    wp_pures
    wp_store
    wp_pures
    wp_load
    wp_pures
    wp_load
    wp_pures
    wp_load
    rw [hprev]
    wp_pures
    wp_store
    wp_pures
    wp_load
    wp_pures
    wp_load
    wp_pures
    wp_load
    rw [hnext]
    wp_pures
    wp_store
    wp_pures
    rw [executeVal_unseal]
    dsimp only [executeValDef]
    wp_pures
    iapply HΦ
    iframe

end wp
end github_com.anishathalye.porcupine
end Perennial
