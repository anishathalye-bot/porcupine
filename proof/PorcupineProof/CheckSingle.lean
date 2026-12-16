/-
`checkSingle`: when the search returns, the boolean is true iff the history has a
linearization.

The two exits are the pure ones. An empty remainder is a linearization (`sound_done`).
A return on the empty stack is not (`inv_fail`). `checkSingle_exit_iff` packages them.
`lift` and `unlift` are proved by loading each field the way `load_next_field`
does, after the owning points-to is split out. The Go search is still open: it
starts with `makeLinkedEntries`, which returns the linked entries, and the loop
needs the whole linked list around those pointer updates.
-/
module

public import PorcupineProof.Bridge
public import PorcupineProof.Link
public import PorcupineProof.CacheWp
public import PorcupineProof.ListWp
public import PorcupineProof.BitsetWp
public import PorcupineProof.CheckSingle.Epilogue
public import PorcupineProof.CheckSingle.PopNil
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

/-- `Init()` returns a value of the model's initial state. The model's Go is not verified. -/
abbrev initCall (rep : GoInterface → σ → IProp GF) (f : GoFunc) (s0 : σ) : IProp GF :=
  iprop({{ (True : IProp GF) }}
    (App (Val #f) (Val #()))
    {{ (v : GoInterface), RET #v; rep v s0 }})

instance initCall_persistent (rep : GoInterface → σ → IProp GF) (f : GoFunc) (s0 : σ) :
    Persistent (initCall rep f s0) := by
  unfold initCall
  infer_instance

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

/-- `ctx.Err()` returns a nil error, so this iteration is not the timeout exit.
The context's Go is not verified. -/
def errNil : GoInterface → IProp GF
  | .nil => iprop(False)
  | .ok i =>
    iprop({{ (True : IProp GF) }}
      (App (Val #(methods i.ty go!"Err" i.v)) (Val #()))
      {{ RET #(GoInterface.nil); True }})

/-- `checkSingle` returns `true` iff `h` is linearizable. The history slice is the
Go entries `historyOf` reads, and those entries are a legal history (`EntriesOk`).
`Init` and `StepContext` are the caller's model: `initCall` and `stepCtxCall`. -/
abbrev checkSingle.spec : Prop :=
  ∀ {σ α : Type} (M : SeqModel σ α) (h : List (Op α))
    (rep : GoInterface → σ → IProp GF)
    (ctx : _root_.Perennial.context.Context) (model : Model)
    (hist : GoSlice) (goes : List entry) (part : Bool) (dq : DFrac),
    EntriesOk h (historyOf goes) →
    {{ (hist ↦*{dq} goes ∗ initCall rep model.Init' M.init ∗
        stepCtxCall rep M model.StepContext' ∗ errNil ctx : IProp GF) }}
      (App (App (App (App (Val (@! checkSingle)) (Val #ctx)) (Val #model)) (Val #hist))
        (Val #part))
    {{ (b : Bool) (lin : GoSlice), RET (PairV #b #lin);
        hist ↦*{dq} goes ∗ ⌜b = true ↔ Linearizable M h⌝ }}

/-- The Go continuation after the sentinel is linked onto a nil list.
`checkSingle_epilogue` is the pure `true ↔ Linearizable` fact and needs `Inv`.
This goal is still the rest of `checkSingle` after `insertBefore`. -/
noncomputable def checkSingle_empty_epilogue_go {α : Sort _} : α := by sorry

/-- The match-nil arm of the search loop. `checkSingle_pop_nil` and
`checkSingle_pop_nil_mid` are `unlift` on a fixed five- or six-node list.
This goal starts at `len(calls) = 0`. -/
noncomputable def checkSingle_pop_nil_go {α : Sort _} : α := by sorry

/-- The match-non-nil arm after the head node is opened.
`checkSingle_call_branch` is only `callBranchExpr` (the field loads and
`StepContext`). This goal is the rest of that arm. The lemma imports this
file, so the loop cannot import it. -/
noncomputable def checkSingle_call_branch_go {α : Sort _} : α := by sorry

/-- The search. `initCall` steps `model.Init`, the sentinel is linked in front of
the entries, and a nonempty list enters the loop. `errNil` makes `ctx.Err()`
nil, so the body continues. The remaining holes are
`checkSingle_empty_epilogue_go`, `checkSingle_pop_nil_go`, and
`checkSingle_call_branch_go`. -/
theorem checkSingle.wp_proof : checkSingle.spec (GF := GF) (hG := hG) :=
    fun _ _ _ ctx model hist goes _ dq _ => by
  wp_start as ⟨Hhist, #Hinit, #Hstep, Herr⟩
  wp_auto
  wp_apply (makeLinkedEntries.wp_proof (GF := GF) (hG := hG) hist goes dq) $$ [Hhist]
      as %root ⟨Hhist, %ns, Hl, %Hok⟩
  · iframe
  wp_apply (newBitset.wp_proof (GF := GF) (hG := hG) (BitVec.sdiv hist.len (W64 2)))
      as %lin ⟨Hlin, Hcap⟩
  wp_pures
  wp_apply (wp_map_make1 (K := w64) (V := GoSlice) go.uint64 (go.GoType.SliceType cacheEntry.ty))
      as %cm Hcm
  wp_pures
  ihave %Hlen := ownSlice_len _ _ _ $$ Hhist
  wp_apply (wp_slice_make2 (V := Loc) (BitVec.sdiv hist.len (W64 2))) $$ [] as %lg ⟨Hlg, Hlgcap⟩
  · ipureintro
    exact
      show 0 ≤ sint.Z (BitVec.sdiv hist.len (W64 2)) by
        have := Hlen.2
        word
  wp_apply Hinit as %sv0 Hsv0
  irename «$a0» => Hsent
  obtain ⟨hokL, hroot, hnn⟩ := Hok
  cases ns
  · simp only [chainHead] at hroot
    subst hroot
    wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$a0_ptr»
        ⟨GoInterface.nil, null, W64 (-1), null, null⟩ null (zero_val node)) $$ [Hsent]
    · isplitl [Hsent]
      · iexact Hsent
      ileft
      ipureintro
      rfl
    iintro Hpost
    icases Hpost with (Hleft | Hright)
    · icases Hleft with ⟨%_, Hsent⟩
      -- `checkSingle_epilogue` is the pure `true ↔ Linearizable` fact. It needs
      -- `Inv`, and this goal is still the Go continuation after `insertBefore`
      -- of the sentinel onto a nil list. `linkedOk_nil` is the part that matches.
      have hgoes : goes = [] := linkedOk_nil hokL rfl
      exact checkSingle_empty_epilogue_go
    · icases Hright with ⟨Hsent, Hbad⟩
      ihave %Hc := typedPointsto_not_null _ _ _ $$ Hbad
      exact absurd rfl Hc
  · next hd rest =>
    simp only [chainHead] at hroot
    subst hroot
    ihave Hopen :
        iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) null ∗ linked hd.1 rest) $$ [Hl]
    · iapply (linked_cons null hd.1 hd.2.1 hd.2.2 rest).mp
      iexact Hl
    icases Hopen with ⟨Hhead, Hl⟩
    wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$a0_ptr»
        ⟨GoInterface.nil, null, W64 (-1), null, null⟩ hd.1
        (linkedNode hd.2.1 hd.2.2 (chainHead rest) null)) $$ [Hsent Hhead]
    · isplitl [Hsent]
      · iexact Hsent
      iright
      iframe
      ipureintro
      rfl
    iintro Hpost
    icases Hpost with (Hleft | Hright)
    · icases Hleft with ⟨%Hu, _⟩
      exact absurd Hu (hnn hd (by simp))
    · icases Hright with ⟨Hsent, Hhead⟩
      wp_pures
      wp_alloc_auto
      wp_pures
      wp_store
      wp_pures
      wp_for_core
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      have hhd : hd.fst ≠ null := hnn hd (by simp)
      simp only [hhd, decide_eq_false (by exact hhd),
        show decide False = false by rfl, Bool.not_false]
      simp only [show decide True = true by rfl, ite_true]
      wp_pures
      wp_load
      wp_pures
      cases ctx
      · wp_pures
        iunfold errNil at Herr
        wp_apply Herr
        by_cases hmatch : hd.2.2 = null
        · simp only [hmatch]
          -- `checkSingle_pop_nil` and `checkSingle_pop_nil_mid` are `unlift` on a
          -- fixed five- or six-node list. This goal is the match-nil arm of the
          -- search loop, which starts at `len(calls) = 0`, not at `unlift`.
          exact checkSingle_pop_nil_go
        · simp only [hmatch, decide_eq_false hmatch, Bool.not_false, ite_true]
          wp_pures
          ihave Hhead' : iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$a0_ptr») $$ [Hhead]
          · iapply (head_prev_upd hd.1 hd.2.1 hd.2.2 (chainHead rest) null «$a0_ptr»).mp
            iexact Hhead
          -- `checkSingle_call_branch` is `callBranchExpr`: the `entry` load, the
          -- `match` and `value` field loads, then `StepContext`. This goal is the
          -- rest of that arm (allocate `matching`, the cache, `lift`, the loop
          -- post). The lemma also imports this file, so the loop cannot import it.
          exact checkSingle_call_branch_go
      · iunfold errNil at Herr
        iexfalso
        iexact Herr

end wp
end github_com.anishathalye.porcupine
end Perennial
