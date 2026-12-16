/-
The id map inside `renumber`: a lookup that reuses an id, and an insert that
assigns a fresh one.

There is no Holt proof of `renumber`. The map is the list `renumberStep` threads,
read from the left, which is what `m[id]` and `m[id] = fresh` do.
-/
module

public import PorcupineProof.Preprocess
public import Perennial.Std.ListLen

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The renumber map, newest assignment on the outside (`renumberStep` prepends). -/
def seenMap (seen : List (w64 × w64)) : GMap w64 w64 :=
  seen.foldr (fun p m => <[p.1 := p.2]> m) ∅

theorem seenMap_nil : seenMap ([] : List (w64 × w64)) = ∅ := by
  simp [seenMap]

theorem seenMap_cons (p : w64 × w64) (seen : List (w64 × w64)) :
    seenMap (p :: seen) = <[p.1 := p.2]> (seenMap seen) := by
  simp [seenMap]

/-- `m[id]` is the first assignment `renumberStep` would find. -/
theorem seenMap_lookup (seen : List (w64 × w64)) (id : w64) :
    seenMap seen !! id = ((seen.find? (fun p => p.1 = id)).map (·.2)) := by
  induction seen with
  | nil => simp [seenMap, List.find?]
  | cons p seen ih =>
    rw [seenMap_cons, List.find?_cons]
    by_cases h : p.1 = id
    · simp only [h, decide_true]
      rw [GMap.lookup_insert]
      rfl
    · simp only [decide_eq_false h]
      rw [GMap.lookup_insert_ne (seenMap seen) p.2 h, ih]

theorem renumberStep_hit {seen : List (w64 × w64)} {n : Nat} {id r : w64}
    (h : seenMap seen !! id = some r) : renumberStep seen n id = (r, seen, n) := by
  have hfind := seenMap_lookup seen id
  rw [h] at hfind
  unfold renumberStep
  cases hfind' : seen.find? (fun p => p.1 = id) with
  | none => simp [hfind'] at hfind
  | some p =>
    have hr : p.2 = r := by simpa [hfind'] using hfind.symm
    have hp : p.1 = id := by
      have := List.find?_some hfind'
      simpa using this
    simp [hfind', hr, hp]

theorem renumberStep_miss {seen : List (w64 × w64)} {n : Nat} {id : w64}
    (h : seenMap seen !! id = none) : renumberStep seen n id = (W64 n, (id, W64 n) :: seen, n + 1) := by
  have hfind := seenMap_lookup seen id
  rw [h] at hfind
  unfold renumberStep
  cases hfind' : seen.find? (fun p => p.1 = id) with
  | some p => simp [hfind'] at hfind
  | none => simp [hfind']

variable [GooseExts]

/-- Ids already assigned, and the next fresh id, after a prefix. -/
def stateAfter (evs : List Event) : List (w64 × w64) × Nat :=
  evs.foldl (fun s e =>
    let step := renumberStep s.1 s.2 e.Id'
    (step.2.1, step.2.2)) ([], 0)

theorem stateAfter_nil : stateAfter [] = ([], 0) := by
  simp [stateAfter]

theorem stateAfter_snoc (evs : List Event) (e : Event) :
    stateAfter (evs ++ [e]) =
      let s := stateAfter evs
      let step := renumberStep s.1 s.2 e.Id'
      (step.2.1, step.2.2) := by
  simp [stateAfter, List.foldl_append]

theorem renumberStep_len {seen : List (w64 × w64)} {n : Nat} {id : w64}
    (h : n = seen.length) :
    (renumberStep seen n id).2.2 = (renumberStep seen n id).2.1.length := by
  unfold renumberStep
  cases hfind : seen.find? (fun p => p.1 = id) with
  | some p =>
    simp [hfind, h]
  | none =>
    simp [hfind, h, List.length_cons]

theorem fold_len (evs : List Event) (seen : List (w64 × w64)) (n : Nat)
    (h : n = seen.length) :
    (evs.foldl (fun s e =>
      let step := renumberStep s.1 s.2 e.Id'
      (step.2.1, step.2.2)) (seen, n)).2 =
      (evs.foldl (fun s e =>
        let step := renumberStep s.1 s.2 e.Id'
        (step.2.1, step.2.2)) (seen, n)).1.length := by
  induction evs generalizing seen n with
  | nil => simpa using h
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (renumberStep_len h)

theorem stateAfter_len (evs : List Event) :
    (stateAfter evs).2 = (stateAfter evs).1.length :=
  fold_len evs [] 0 rfl

theorem fold_le (evs : List Event) (seen : List (w64 × w64)) (n : Nat)
    (h : n = seen.length) :
    (evs.foldl (fun s e =>
      let step := renumberStep s.1 s.2 e.Id'
      (step.2.1, step.2.2)) (seen, n)).2 ≤ n + evs.length := by
  induction evs generalizing seen n with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hlen := renumberStep_len (id := e.Id') h
    have ih' := ih (renumberStep seen n e.Id').2.1 (renumberStep seen n e.Id').2.2 hlen
    unfold renumberStep at ih' ⊢
    cases hfind : seen.find? (fun p => p.1 = e.Id') with
    | some _ =>
      simp only [hfind] at ih' ⊢
      omega
    | none =>
      simp only [hfind] at ih' ⊢
      omega

theorem stateAfter_le (evs : List Event) : (stateAfter evs).2 ≤ evs.length := by
  simpa [stateAfter] using fold_le evs [] 0 rfl

/-- One more event extends `renumberGo` by the id `renumberStep` assigns. -/
theorem renumberGo_snoc (pref : List Event) (e : Event) (seen : List (w64 × w64)) (n : Nat) :
    renumberGo (pref ++ [e]) seen n =
      let s := pref.foldl (fun st ev =>
        let step := renumberStep st.1 st.2 ev.Id'
        (step.2.1, step.2.2)) (seen, n)
      renumberGo pref seen n ++
        [{ e with Id' := (renumberStep s.1 s.2 e.Id').1 }] := by
  induction pref generalizing seen n with
  | nil =>
    simp [renumberGo, List.foldl]
  | cons e0 es ih =>
    simp only [List.cons_append, renumberGo, List.foldl_cons]
    -- the head step is shared; the tail is the induction hypothesis
    simp only [ih]

theorem renumbered_snoc (evs : List Event) (e : Event) :
    renumbered (evs ++ [e]) =
      let s := stateAfter evs
      renumbered evs ++ [{ e with Id' := (renumberStep s.1 s.2 e.Id').1 }] := by
  simp only [renumbered, stateAfter, renumberGo_snoc]

theorem take_succ_get (evs : List Event) (k : Nat) (hk : k < evs.length) :
    evs.take (k + 1) = evs.take k ++ [evs[k]] := by
  induction evs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take, List.getElem_cons_succ, List.cons_append]
      exact congrArg (fun t => a :: t) (ih k (Nat.lt_of_succ_lt_succ hk))

section wp
variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- One pass of `renumber`, including the id-map lookup and the insert of a fresh id. -/
theorem renumber_wp : renumber.spec (GF := GF) (hG := hG) :=
    fun sl evs dq hlen => by
  wp_start as Hev
  ihave %Hlen := ownSlice_len _ _ _ $$ Hev
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := w64) go.int go.int) as %mref Hm
  have hnil : (zero_val GoSlice : GoSlice) = slice.nil := rfl
  rw [hnil] at *
  ihave Hnil : ((slice.nil : GoSlice) ↦* ([] : List Event) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap0 : (ownSliceCap Event slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  ihave HI : (∃ (idx next : w64) (out : GoSlice) (es : List Event) (gm : GMap w64 w64)
      (v : Event),
      "i" ∷ i_ptr ↦ idx ∗
      "id" ∷ id_ptr ↦ next ∗
      "e" ∷ e_ptr ↦ out ∗
      "Hes" ∷ out ↦* es ∗
      "Hcap" ∷ ownSliceCap Event out (DFrac.own 1) ∗
      "Hm" ∷ mref ↦$ gm ∗
      "v" ∷ v_ptr ↦ v ∗
      "%Hi" ∷ ⌜es = renumbered (evs.take (sint.nat idx)) ∧ 0 ≤ sint.Z idx ∧
        sint.Z idx ≤ sint.Z sl.len ∧
        gm = seenMap (stateAfter (evs.take (sint.nat idx))).1 ∧
        next = W64 (stateAfter (evs.take (sint.nat idx))).2⌝ : IProp GF) $$ [i id e Hnil Hcap0 Hm v]
  · iexists (W64 0), (W64 0), slice.nil, [], (∅ : GMap w64 w64), _
    iframe
    ipureintro
    refine ⟨?_, by word, by word, ?_, ?_⟩
    · rw [show sint.nat (W64 0) = 0 by rfl, List.take_zero, renumbered, renumberGo]
    · rw [show sint.nat (W64 0) = 0 by rfl, List.take_zero, stateAfter_nil, seenMap_nil]
    · have hz : sint.nat (W64 0) = 0 := by word
      rw [hz, List.take_zero, stateAfter_nil]
      rfl
  wp_for HI
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z sl.len := ⟨Hi.2.1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem evs (sint.nat idx) as ev
    wp_apply wp_load_slice_index sl (sint.Z idx) evs dq ev Hi.2.1 $$ [Hev] as Hev
    · iframe
      ipureintro
      exact Hev_lookup
    wp_apply (wp_map_lookup2 go.int go.int mref gm ev.Id' (DFrac.own 1)) $$ Hm as Hm
    wp_pures
    cases hlu : gm !! ev.Id' with
    | none =>
      simp only [hlu, Option.isSome_none, decide_eq_false (by decide : ¬(false = true))]
      wp_auto
      let e' : Event := { ev with Id' := next }
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType Event.ty))))
        (Val (LiteralValueV _)))
      iapply (wp_slice_literal (V := Event) (t := Event.ty) [e'] _)
      wp_pures
      isplitl []
      · ipureintro; rfl
      · iintro %one ⟨Hone, -⟩
        wp_apply (wp_slice_append (V := Event) (t := Event.ty) out es
          (slice.mk one _ _) [e'] (DFrac.own 1)) $$ [Hes Hcap Hone] as %out' ⟨Hes, Hcap, -⟩
        · iframe
        wp_apply +noauto wp_mapInsert $$ Hm as Hm
        wp_pures
        wp_load
        wp_pures
        wp_store
        wp_pures
        wp_for_post
        iframe
        rcases Hi with ⟨hes, h0, hleB, hgm, hnx⟩
        have hklt : sint.nat idx < evs.length := by rw [Hlen.1]; word
        have heq : evs[sint.nat idx] = ev := by
          have hsome : evs[sint.nat idx]? = some (evs[sint.nat idx]) :=
            List.getElem?_eq_getElem hklt
          rw [Hev_lookup] at hsome
          exact Option.some.inj hsome.symm
        have hsn : sint.nat (idx + W64 1) = sint.nat idx + 1 := by word
        have hstep := renumberStep_miss
          (seen := (stateAfter (evs.take (sint.nat idx))).1)
          (n := (stateAfter (evs.take (sint.nat idx))).2)
          (id := ev.Id') (h := by rw [← hgm]; exact hlu)
        have hadd : next + W64 1 = W64 ((stateAfter (evs.take (sint.nat idx))).2 + 1) := by
          rw [hnx]
          have hbound := stateAfter_le (evs.take (sint.nat idx))
          have htakelen : (evs.take (sint.nat idx)).length ≤ evs.length := by
            simpa [List.length_take] using Nat.min_le_right (sint.nat idx) evs.length
          word
        iexists (idx + W64 1), (next + W64 1), out', (es ++ [e']),
          (<[ev.Id' := next]> gm), ev
        iframe
        ipureintro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hsn, take_succ_get evs _ hklt, renumbered_snoc, hes, heq]
          simpa [e', hstep, hnx]
        · word
        · word
        · rw [hsn, take_succ_get evs _ hklt, stateAfter_snoc, heq]
          simp [hstep, seenMap_cons, hgm, hnx]
        · rw [hsn, take_succ_get evs _ hklt, stateAfter_snoc, heq]
          simpa [hstep, hadd]
    | some r =>
      simp only [hlu, Option.isSome_some, _root_.decide_true]
      wp_auto
      let e' : Event := { ev with Id' := r }
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType Event.ty))))
        (Val (LiteralValueV _)))
      iapply (wp_slice_literal (V := Event) (t := Event.ty) [e'] _)
      wp_pures
      isplitl []
      · ipureintro; rfl
      · iintro %one ⟨Hone, -⟩
        wp_apply (wp_slice_append (V := Event) (t := Event.ty) out es
          (slice.mk one _ _) [e'] (DFrac.own 1)) $$ [Hes Hcap Hone] as %out' ⟨Hes, Hcap, -⟩
        · iframe
        wp_for_post
        iframe
        rcases Hi with ⟨hes, h0, hleB, hgm, hnx⟩
        have hklt : sint.nat idx < evs.length := by rw [Hlen.1]; word
        have heq : evs[sint.nat idx] = ev := by
          have hsome : evs[sint.nat idx]? = some (evs[sint.nat idx]) :=
            List.getElem?_eq_getElem hklt
          rw [Hev_lookup] at hsome
          exact Option.some.inj hsome.symm
        have hsn : sint.nat (idx + W64 1) = sint.nat idx + 1 := by word
        iexists (idx + W64 1), next, out', (es ++ [e']), gm, ev
        iframe
        ipureintro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hsn, take_succ_get evs _ hklt, renumbered_snoc, hes, heq]
          have hstep := renumberStep_hit
            (seen := (stateAfter (evs.take (sint.nat idx))).1)
            (n := (stateAfter (evs.take (sint.nat idx))).2)
            (id := ev.Id') (r := r) (h := by rw [← hgm]; exact hlu)
          simp [e', hstep]
        · word
        · word
        · rw [hsn, take_succ_get evs _ hklt, stateAfter_snoc, heq]
          have hstep := renumberStep_hit
            (seen := (stateAfter (evs.take (sint.nat idx))).1)
            (n := (stateAfter (evs.take (sint.nat idx))).2)
            (id := ev.Id') (r := r) (h := by rw [← hgm]; exact hlu)
          simp [hstep, hgm]
        · rw [hsn, take_succ_get evs _ hklt, stateAfter_snoc, heq]
          have hstep := renumberStep_hit
            (seen := (stateAfter (evs.take (sint.nat idx))).1)
            (n := (stateAfter (evs.take (sint.nat idx))).2)
            (id := ev.Id') (r := r) (h := by rw [← hgm]; exact hlu)
          simp [hstep, hnx]
  · have h0 : 0 ≤ sint.Z idx := Hi.2.1
    have hle : sint.Z idx ≤ sint.Z sl.len := Hi.2.2.1
    have hi : sint.nat idx = evs.length := by rw [Hlen.1]; word
    rw [Hi.1, hi, List.take_length]
    iapply HΦ
    iframe

theorem renumber.wp_proof : renumber.spec (GF := GF) (hG := hG) :=
  renumber_wp

end wp

end github_com.anishathalye.porcupine
end Perennial
