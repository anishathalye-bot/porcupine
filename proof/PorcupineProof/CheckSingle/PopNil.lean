/-
The pop taken when the cursor node is a return (`match` is nil).

`unlift` splices the top call and that return back into the list.
`inv_pop` is the invariant the loop continues from: the frame below, one entry
past the call. The empty stack is `inv_fail` (the epilogue). A call (`match`
not nil) is the other branch.
-/
module

public import PorcupineProof.Bridge
public import PorcupineProof.Link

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

theorem pt_node (n : Loc) (e : entry) (m nxt prv : Loc) :
    BiEntails (iprop(n ↦ (⟨e.value', m, e.id', nxt, prv⟩ : node)) : IProp GF)
      (iprop(n ↦ linkedNode e m nxt prv) : IProp GF) := by
  unfold linkedNode
  exact ⟨.rfl, .rfl⟩

/-- The five nodes `unlift` writes, once the return is back at the end. -/
theorem linked_restored_end
    (pLoc c n mp r : Loc) (pe ce ne mpe re : entry) (pm nm mpm : Loc) :
    (iprop(pLoc ↦ (⟨pe.value', pm, pe.id', c, null⟩ : node) ∗
      c ↦ linkedNode ce r n pLoc ∗
        n ↦ (⟨ne.value', nm, ne.id', mp, c⟩ : node) ∗
          mp ↦ (⟨mpe.value', mpm, mpe.id', r, n⟩ : node) ∗
            r ↦ linkedNode re null null mp) : IProp GF) ⊢
    linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null)] := by
  iintro H
  icases H with ⟨Hp, H⟩
  icases H with ⟨Hc, H⟩
  icases H with ⟨Hn, H⟩
  icases H with ⟨Hmp, Hr⟩
  iapply (linked_cons null pLoc pe pm
      [(c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null)]).mpr
  simp only [chainHead]
  isplitl [Hp]
  · iapply (pt_node pLoc pe pm c null).mp
    iexact Hp
  iapply (linked_cons pLoc c ce r [(n, ne, nm), (mp, mpe, mpm), (r, re, null)]).mpr
  simp only [chainHead]
  isplitl [Hc]
  · iexact Hc
  iapply (linked_cons c n ne nm [(mp, mpe, mpm), (r, re, null)]).mpr
  simp only [chainHead]
  isplitl [Hn]
  · iapply (pt_node n ne nm mp c).mp
    iexact Hn
  iapply (linked_cons n mp mpe mpm [(r, re, null)]).mpr
  simp only [chainHead]
  isplitl [Hmp]
  · iapply (pt_node mp mpe mpm r n).mp
    iexact Hmp
  iapply (linked_cons mp r re null []).mpr
  simp only [chainHead, linked]
  isplitl [Hr]
  · iexact Hr
  itrivial

/-- The cursor is a return (`match` nil) at the end of the list, the stack has a
frame, and `unlift` of that frame's call restores `linked` and `Inv`. -/
theorem checkSingle_pop_nil
    {σ α : Type} (M : SeqModel σ α) (hist : List (Op α)) (es : List Entry)
    (f : Frame σ) (fs : List (Frame σ)) (s : σ) (p : Nat)
    (cache : List ((Nat → Prop) × σ)) (e : Entry)
    (pLoc c n mp r : Loc)
    (pe ce ne mpe re : entry) (pm nm mpm : Loc)
    (hes : EntriesOk hist es)
    (hinv : Inv M hist es (f :: fs) s p cache)
    (hp : (rem es (ids (f :: fs)))[p]? = some e)
    (he : e = theoryOf re) (hkind : re.kind' = true)
    (hcp : c ≠ pLoc) (hcn : c ≠ n) (hcr : c ≠ r) (hcmp : c ≠ mp)
    (hpn : pLoc ≠ n) (hpr : pLoc ≠ r) (hpmp : pLoc ≠ mp)
    (hnr : n ≠ r) (hnmp : n ≠ mp) (hrmp : r ≠ mp) :
    {{ (c ↦ linkedNode ce r n pLoc ∗
        pLoc ↦ linkedNode pe pm n null ∗
        n ↦ linkedNode ne nm mp pLoc ∗
        r ↦ linkedNode re null null mp ∗
        mp ↦ linkedNode mpe mpm null n : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null)] ∗
          ⌜Inv M hist es fs f.pre (f.pos + 1) cache⌝ }} := by
  have hret : e.isRet = true := by
    rw [he, theoryOf, hkind]
  iintro %Φ Hpre HΦ
  wp_apply +noauto (unlift_end.wp_proof (GF := GF) (hG := hG) c pLoc n r mp
      (linkedNode ce r n pLoc)
      (linkedNode pe pm n null)
      (linkedNode ne nm mp pLoc)
      (linkedNode re null null mp)
      (linkedNode mpe mpm null n)
      (by unfold linkedNode; rfl) (by unfold linkedNode; rfl) (by unfold linkedNode; rfl)
      (by unfold linkedNode; rfl) (by unfold linkedNode; rfl)
      hcp hcn hcr hcmp hpn hpr hpmp hnr hnmp hrmp) $$ Hpre as ⟨Hc, Hp, Hn, Hr, Hmp⟩
  ihave Hl : linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null)]
      $$ [Hp Hc Hn Hmp Hr]
  · iapply linked_restored_end
    isplitl [Hp]
    · iexact Hp
    isplitl [Hc]
    · iexact Hc
    isplitl [Hn]
    · iexact Hn
    isplitl [Hmp]
    · iexact Hmp
    iexact Hr
  iapply HΦ
  iframe
  ipureintro
  exact inv_pop hes hinv hp hret

/-- Six nodes, the return's successor included (`unlift_mid`). -/
theorem linked_restored_mid
    (pLoc c n mp r mn : Loc) (pe ce ne mpe re mne : entry) (pm nm mpm mnm : Loc) :
    (iprop(pLoc ↦ (⟨pe.value', pm, pe.id', c, null⟩ : node) ∗
      c ↦ linkedNode ce r n pLoc ∗
        n ↦ (⟨ne.value', nm, ne.id', mp, c⟩ : node) ∗
          mp ↦ (⟨mpe.value', mpm, mpe.id', r, n⟩ : node) ∗
            r ↦ linkedNode re null mn mp ∗
              mn ↦ (⟨mne.value', mnm, mne.id', null, r⟩ : node)) : IProp GF) ⊢
    linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null),
      (mn, mne, mnm)] := by
  iintro H
  icases H with ⟨Hp, H⟩
  icases H with ⟨Hc, H⟩
  icases H with ⟨Hn, H⟩
  icases H with ⟨Hmp, H⟩
  icases H with ⟨Hr, Hmn⟩
  iapply (linked_cons null pLoc pe pm
      [(c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null), (mn, mne, mnm)]).mpr
  simp only [chainHead]
  isplitl [Hp]
  · iapply (pt_node pLoc pe pm c null).mp
    iexact Hp
  iapply (linked_cons pLoc c ce r
      [(n, ne, nm), (mp, mpe, mpm), (r, re, null), (mn, mne, mnm)]).mpr
  simp only [chainHead]
  isplitl [Hc]
  · iexact Hc
  iapply (linked_cons c n ne nm [(mp, mpe, mpm), (r, re, null), (mn, mne, mnm)]).mpr
  simp only [chainHead]
  isplitl [Hn]
  · iapply (pt_node n ne nm mp c).mp
    iexact Hn
  iapply (linked_cons n mp mpe mpm [(r, re, null), (mn, mne, mnm)]).mpr
  simp only [chainHead]
  isplitl [Hmp]
  · iapply (pt_node mp mpe mpm r n).mp
    iexact Hmp
  iapply (linked_cons mp r re null [(mn, mne, mnm)]).mpr
  simp only [chainHead]
  isplitl [Hr]
  · iexact Hr
  iapply (linked_cons r mn mne mnm []).mpr
  simp only [chainHead, linked]
  isplitl [Hmn]
  · iapply (pt_node mn mne mnm null r).mp
    iexact Hmn
  itrivial

/-- The same pop when the return is not the last node. -/
theorem checkSingle_pop_nil_mid
    {σ α : Type} (M : SeqModel σ α) (hist : List (Op α)) (es : List Entry)
    (f : Frame σ) (fs : List (Frame σ)) (s : σ) (p : Nat)
    (cache : List ((Nat → Prop) × σ)) (e : Entry)
    (pLoc c n mp r mn : Loc)
    (pe ce ne mpe re mne : entry) (pm nm mpm mnm : Loc)
    (hes : EntriesOk hist es)
    (hinv : Inv M hist es (f :: fs) s p cache)
    (hp : (rem es (ids (f :: fs)))[p]? = some e)
    (he : e = theoryOf re) (hkind : re.kind' = true)
    (hmnn : mn ≠ null)
    (hcp : c ≠ pLoc) (hcn : c ≠ n) (hcr : c ≠ r) (hcmp : c ≠ mp) (hcmn : c ≠ mn)
    (hpn : pLoc ≠ n) (hpr : pLoc ≠ r) (hpmp : pLoc ≠ mp) (hpmn : pLoc ≠ mn)
    (hnr : n ≠ r) (hnmp : n ≠ mp) (hnmn : n ≠ mn)
    (hrmp : r ≠ mp) (hrmn : r ≠ mn) (hmpmn : mp ≠ mn) :
    {{ (c ↦ linkedNode ce r n pLoc ∗
        pLoc ↦ linkedNode pe pm n null ∗
        n ↦ linkedNode ne nm mp pLoc ∗
        r ↦ linkedNode re null mn mp ∗
        mp ↦ linkedNode mpe mpm mn n ∗
        mn ↦ linkedNode mne mnm null mp : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null),
            (mn, mne, mnm)] ∗
          ⌜Inv M hist es fs f.pre (f.pos + 1) cache⌝ }} := by
  have hret : e.isRet = true := by
    rw [he, theoryOf, hkind]
  iintro %Φ Hpre HΦ
  wp_apply +noauto (unlift_mid.wp_proof (GF := GF) (hG := hG) c pLoc n r mp mn
      (linkedNode ce r n pLoc)
      (linkedNode pe pm n null)
      (linkedNode ne nm mp pLoc)
      (linkedNode re null mn mp)
      (linkedNode mpe mpm mn n)
      (linkedNode mne mnm null mp)
      (by unfold linkedNode; rfl) (by unfold linkedNode; rfl) (by unfold linkedNode; rfl)
      (by unfold linkedNode; rfl) (by unfold linkedNode; rfl) hmnn
      hcp hcn hcr hcmp hcmn hpn hpr hpmp hpmn hnr hnmp hnmn hrmp hrmn hmpmn)
      $$ Hpre as ⟨Hc, Hp, Hn, Hr, Hmp, Hmn⟩
  ihave Hl : linked null [(pLoc, pe, pm), (c, ce, r), (n, ne, nm), (mp, mpe, mpm), (r, re, null),
      (mn, mne, mnm)] $$ [Hp Hc Hn Hmp Hr Hmn]
  · iapply linked_restored_mid
    isplitl [Hp]
    · iexact Hp
    isplitl [Hc]
    · iexact Hc
    isplitl [Hn]
    · iexact Hn
    isplitl [Hmp]
    · iexact Hmp
    isplitl [Hr]
    · iexact Hr
    iexact Hmn
  iapply HΦ
  iframe
  ipureintro
  exact inv_pop hes hinv hp hret

end wp

end github_com.anishathalye.porcupine
end Perennial
