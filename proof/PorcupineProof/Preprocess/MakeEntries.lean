/-
Copyright (c) 2026 Upamanyu Sharma

Adapted from mit-pdos/etcd-grove at
`25017256b9ed3589b6a41bf50cabf9fbcd78e354`:
`Proof/github_com/anishathalye/porcupine/byTime__Len.lean`,
`byTime__Less.lean`, `byTime__Swap.lean`, `makeEntries.lean`,
the `entryLt` argument in `Entries.lean`, and `Proof/sort/Sort.lean`.
MIT license, as in that repository's `LICENSE`.

`makeEntries` builds each operation's call and return, then `sort.Sort`s them.
`makeEntries.spec` asks only for a permutation of those pairs. `sort.Sort` is
proved for at most `2^62` entries and reads `math/bits.Len`, so this theorem
assumes `ops.length ≤ 2^61` (two entries each) and `sort`'s package init.
-/
module

public import PorcupineProof.Preprocess
public import Perennial.Proof.sort
public import Perennial.Proof.slices.SortBasics
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open slices

section pure
variable [GooseExts]

/-- `byTime.Less`: earlier time, or at the same time a call before a return. -/
def entryLt (a b : entry) : Bool :=
  if a.time' = b.time' then (!a.kind' && b.kind') else decide (sint.Z a.time' < sint.Z b.time')

theorem entryLt_iff (a b : entry) :
    entryLt a b = true ↔
      sint.Z a.time' < sint.Z b.time' ∨
        (sint.Z a.time' = sint.Z b.time' ∧ a.kind' = false ∧ b.kind' = true) := by
  unfold entryLt
  have hz : a.time' = b.time' ↔ sint.Z a.time' = sint.Z b.time' := by
    constructor
    · intro h; rw [h]
    · intro h; exact BitVec.toInt_inj.mp h
  by_cases h : a.time' = b.time'
  · simp only [h, ↓reduceIte]
    cases a.kind' <;> cases b.kind' <;> simp
  · rw [ite_eq_right h]
    simp only [decide_eq_true_eq]
    constructor
    · intro hh; exact Or.inl hh
    · rintro (hh | ⟨heq, -, -⟩)
      · exact hh
      · exact False.elim (h (hz.mpr heq))

theorem entryLt_swo : StrictWeakOrder (fun a b : entry => entryLt a b = true) := by
  simp only [entryLt_iff]
  exact {
    strict_weak_order_irrefl := fun _ h => by
      rcases h with h | h
      · exact Int.lt_irrefl _ h
      · rw [h.2.1] at h; exact Bool.false_ne_true h.2.2
    strict_weak_order_trans := fun a b c h1 h2 => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (Int.lt_trans h1 h2)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · rw [h1.2.2] at h2; exact absurd h2.2.1 (by simp)
    strict_weak_order_equiv := {
      refl := fun a => ⟨fun h => by
          rcases h with h | h
          · exact Int.lt_irrefl _ h
          · rw [h.2.1] at h; exact Bool.false_ne_true h.2.2,
        fun h => by
          rcases h with h | h
          · exact Int.lt_irrefl _ h
          · rw [h.2.1] at h; exact Bool.false_ne_true h.2.2⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun {a b c} h1 h2 => by
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        simp only [not_or, not_and] at h1a h1b h2a h2b
        have tab : sint.Z a.time' = sint.Z b.time' := by omega
        have tbc : sint.Z b.time' = sint.Z c.time' := by omega
        have kab : a.kind' = b.kind' := by
          cases ha : a.kind' <;> cases hb : b.kind' <;> simp_all
        have kbc : b.kind' = c.kind' := by
          cases hb : b.kind' <;> cases hc : c.kind' <;> simp_all
        simp only [not_or, not_and]
        refine ⟨⟨by omega, fun _ hk => ?_⟩, ⟨by omega, fun _ hk => ?_⟩⟩
        · rw [← kbc, ← kab, hk]; exact Bool.false_ne_true
        · rw [kab, kbc, hk]; exact Bool.false_ne_true } }

theorem rawEntries_nil : rawEntries ([] : List Operation) = [] := by
  simp [rawEntries]

theorem rawEntries_snoc (l : List Operation) (o : Operation) :
    rawEntries (l ++ [o]) = rawEntries l ++ rawPair l.length o := by
  unfold rawEntries
  rw [List.zipIdx_append, List.flatMap_append, List.zipIdx_singleton]
  simp [rawPair]

/-- `W64` is `BitVec.ofInt`. The two associations of `n + 1 + k` are the same integer. -/
theorem W64_add_assoc (n k : Nat) :
    W64 ((n : Int) + 1 + (k : Int)) = W64 ((n : Int) + ((k : Int) + 1)) := by
  congr 1
  omega

theorem rawEntries_length (ops : List Operation) : (rawEntries ops).length = 2 * ops.length := by
  unfold rawEntries
  suffices h : ∀ n, ((ops.zipIdx n).flatMap fun (op, i) => rawPair i op).length = 2 * ops.length by
    simpa using h 0
  intro n
  induction ops generalizing n with
  | nil => simp [rawPair]
  | cons _ ops ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih]
    simp [rawPair, List.length_cons, List.length_nil]
    omega

/-- The call entry of operation `o`, numbered `k`. -/
def callE (o : Operation) (k : Nat) : entry :=
  entry.mk false o.Input' (W64 k) o.Call' o.ClientId' o.Metadata'

/-- The return entry of operation `o`, numbered `k`. -/
def retE (o : Operation) (k : Nat) : entry :=
  entry.mk true o.Output' (W64 k) o.Return' o.ClientId' o.Metadata'

theorem rawPair_eq (i : Nat) (op : Operation) : rawPair i op = [callE op i, retE op i] := rfl

/-- The id `rawPair` stores does not depend on how `n + 1 + k` is associated. -/
theorem rawPair_shift (n k : Nat) (op : Operation) :
    (rawPair (n + (k + 1)) op)[0]? = (rawPair (n + 1 + k) op)[0]? := by
  have hnat : n + (k + 1) = n + 1 + k := by omega
  have hid : W64 ((n : Int) + ((k : Int) + 1)) = W64 ((n : Int) + 1 + (k : Int)) :=
    (W64_add_assoc n k).symm
  simp [rawPair, hnat, hid]

theorem mem_rawEntries {ops : List Operation} {e : entry} :
    e ∈ rawEntries ops ↔ ∃ k o, ops[k]? = some o ∧ (e = callE o k ∨ e = retE o k) := by
  unfold rawEntries
  simp only [List.mem_flatMap, rawPair_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨o, k⟩, hm, he⟩
    exact ⟨k, o, List.mk_mem_zipIdx_iff_getElem?.1 hm, he⟩
  · rintro ⟨k, o, hk, he⟩
    exact ⟨(o, k), List.mk_mem_zipIdx_iff_getElem?.2 hk, he⟩

theorem sintZ_W64_small {k : Nat} (h : (k : Int) < 2 ^ 60) : sint.Z (W64 k) = k := by
  word

theorem entryOf_callE (o : Operation) {k : Nat} (hk : (k : Int) < 2 ^ 60) :
    entryOf (callE o k) = ⟨false, k⟩ := by
  simp only [entryOf, callE, sintZ_W64_small hk, Int.toNat_natCast]

theorem entryOf_retE (o : Operation) {k : Nat} (hk : (k : Int) < 2 ^ 60) :
    entryOf (retE o k) = ⟨true, k⟩ := by
  simp only [entryOf, retE, sintZ_W64_small hk, Int.toNat_natCast]

/-- What an entry of `rawEntries ops` carries. -/
theorem rawEntries_facts {ops : List Operation} {e : entry} (hn : (ops.length : Int) < 2 ^ 60)
    (he : e ∈ rawEntries ops) :
    ∃ (k : Nat) (o : Operation), ops[k]? = some o ∧ sint.Z e.id' = k ∧
      (if e.kind' then e.value' = o.Output' ∧ e.time' = o.Return'
       else e.value' = o.Input' ∧ e.time' = o.Call') := by
  obtain ⟨k, o, hk, he⟩ := mem_rawEntries.1 he
  have hlt : k < ops.length := (List.getElem?_eq_some_iff.1 hk).1
  have hz : sint.Z (W64 k) = k := sintZ_W64_small (by omega)
  refine ⟨k, o, hk, ?_, ?_⟩
  · rcases he with rfl | rfl <;> exact hz
  · rcases he with rfl | rfl <;> simp [callE, retE]

theorem histOf_getElem? (ops : List Operation) (k : Nat) :
    (histOf ops)[k]? = (ops[k]?).map opOf := by
  simp [histOf]

/-- An entry's abstract time is its Go time. -/
theorem timeOf_entryOf {ops : List Operation} {e : entry} (hn : (ops.length : Int) < 2 ^ 60)
    (he : e ∈ rawEntries ops) :
    Theory.timeOf (histOf ops) (entryOf e) = sint.Z e.time' := by
  obtain ⟨k, o, hk, hid, hv⟩ := rawEntries_facts hn he
  unfold Theory.timeOf entryOf
  simp only [hid, Int.toNat_natCast, histOf_getElem?, hk, Option.map_some]
  cases hkd : e.kind' <;> simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · rw [hv.2]; rfl
  · rw [hv.2]; rfl

/-- On entries of `rawEntries ops`, `Less` is `entryLt`. -/
theorem less_entryOf {ops : List Operation} {a b : entry} (hn : (ops.length : Int) < 2 ^ 60)
    (ha : a ∈ rawEntries ops) (hb : b ∈ rawEntries ops) :
    Theory.Less (histOf ops) (entryOf a) (entryOf b) ↔ entryLt a b = true := by
  rw [entryLt_iff]
  unfold Theory.Less
  rw [timeOf_entryOf hn ha, timeOf_entryOf hn hb]
  rfl

/-- A sorted permutation of `rawEntries ops` is what `makeEntries` promises. -/
theorem entriesFor_of_sorted {ops : List Operation} {es : List entry} (hok : HistOk ops)
    (hp : (rawEntries ops).Perm es)
    (hs : ∀ (i j : Nat) (a b : entry), es[i]? = some a → es[j]? = some b → i < j →
      entryLt b a = false) :
    EntriesFor (histOf ops) es := by
  obtain ⟨hn, hcr⟩ := hok
  have hmem : ∀ e, e ∈ es → e ∈ rawEntries ops := fun e h => hp.symm.subset h
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hp.length_eq, rawEntries_length]; simp [histOf]
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij hl
    have ha := List.getElem_mem hi
    have hb := List.getElem_mem hj
    rw [less_entryOf hn (hmem _ hb) (hmem _ ha)] at hl
    rw [hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij] at hl
    exact Bool.false_ne_true hl
  · intro e
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨k, o, hk, hid, -⟩ := rawEntries_facts hn (hmem x hx)
      simp only [entryOf, hid, Int.toNat_natCast, histOf, List.length_map]
      exact (List.getElem?_eq_some_iff.1 hk).1
    · intro he
      simp only [histOf, List.length_map] at he
      obtain ⟨o, ho⟩ : ∃ o, ops[e.id]? = some o := ⟨_, List.getElem?_eq_getElem he⟩
      have hz : (e.id : Int) < 2 ^ 60 := by omega
      let x := if e.isRet then retE o e.id else callE o e.id
      have hx : x ∈ rawEntries ops := by
        rw [mem_rawEntries]
        refine ⟨e.id, o, ho, ?_⟩
        by_cases h : e.isRet <;> simp [x, h]
      refine List.mem_map.2 ⟨x, hp.subset hx, ?_⟩
      cases e with
      | mk r k =>
        cases r
        · exact entryOf_callE o hz
        · exact entryOf_retE o hz
  · intro o ho
    simp only [histOf, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    exact hcr o' ho'
  · intro e he
    obtain ⟨k, o, hk, hid, hv⟩ := rawEntries_facts hn (hmem e he)
    refine ⟨by omega, opOf o, ?_, ?_⟩
    · rw [hid, Int.toNat_natCast, histOf_getElem?, hk]; rfl
    · cases hkd : e.kind' <;> simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      · exact ⟨hv.1, by rw [hv.2]; rfl⟩
      · exact ⟨hv.1, by rw [hv.2]; rfl⟩

end pure

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

theorem entry_time_acc (sl : GoSlice) (es : List entry) (dq : DFrac) (i : w64) (a : entry)
    (hi : 0 ≤ sint.Z i) (ha : es[sint.nat i]? = some a) :
    (sl ↦*{dq} es : IProp GF) ⊢
      typedPointsto (structFieldRef entry go!"time" (sliceIndexRef entry (sint.Z i) sl)) a.time' dq ∗
      (typedPointsto (structFieldRef entry go!"time" (sliceIndexRef entry (sint.Z i) sl)) a.time' dq -∗
        sl ↦*{dq} es) := by
  iintro Hs
  icases ownSlice_elem_acc (sint.Z i) a sl dq es hi ha $$ Hs with ⟨He, Hclose⟩
  ihave ⟨Ht, Hback⟩ :=
    (entry.entry_access_load_time (sliceIndexRef entry (sint.Z i) sl) a dq).access_strict $$ He
  iframe Ht
  iintro Ht
  ihave He := Hback $$ Ht
  ispecialize Hclose $$ %a
  ihave Hs := Hclose $$ He
  have hset : es.set (sint.nat i) a = es := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
    rw [← heq]
    exact List.set_getElem_self hlt
  rw [show (sint.Z i).toNat = sint.nat i from rfl, hset]
  iexact Hs

theorem entry_kind_acc (sl : GoSlice) (es : List entry) (dq : DFrac) (i : w64) (a : entry)
    (hi : 0 ≤ sint.Z i) (ha : es[sint.nat i]? = some a) :
    (sl ↦*{dq} es : IProp GF) ⊢
      typedPointsto (structFieldRef entry go!"kind" (sliceIndexRef entry (sint.Z i) sl)) a.kind' dq ∗
      (typedPointsto (structFieldRef entry go!"kind" (sliceIndexRef entry (sint.Z i) sl)) a.kind' dq -∗
        sl ↦*{dq} es) := by
  iintro Hs
  icases ownSlice_elem_acc (sint.Z i) a sl dq es hi ha $$ Hs with ⟨He, Hclose⟩
  ihave ⟨Hk, Hback⟩ :=
    (entry.entry_access_load_kind (sliceIndexRef entry (sint.Z i) sl) a dq).access_strict $$ He
  iframe Hk
  iintro Hk
  ihave He := Hback $$ Hk
  ispecialize Hclose $$ %a
  ihave Hs := Hclose $$ He
  have hset : es.set (sint.nat i) a = es := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
    rw [← heq]
    exact List.set_getElem_self hlt
  rw [show (sint.Z i).toNat = sint.nat i from rfl, hset]
  iexact Hs

/-- `byTime.Len` is the length of the slice. -/
theorem byTime.Len.wp_proof :
    ∀ (sl : GoSlice) (es : List entry) (dq : DFrac),
      {{ (sl ↦*{dq} es : IProp GF) }}
        (App (Val (sl @!! byTime.ty @!! go!"Len")) (Val #()))
      {{ RET #(W64 es.length); sl ↦*{dq} es }} := by
  intro sl es dq
  wp_start as Hs
  wp_auto
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  rw [show sl.len = W64 (es.length : Int) by word]
  iapply HΦ
  iexact Hs

/-- `byTime.Swap(i, j)` exchanges the two entries. -/
theorem byTime.Swap.wp_proof :
    ∀ (sl : GoSlice) (es : List entry) (i j : w64) (a b : entry),
      0 ≤ sint.Z i → 0 ≤ sint.Z j → es[sint.nat i]? = some a → es[sint.nat j]? = some b →
      {{ (sl ↦* es : IProp GF) }}
        (App (App (Val (sl @!! byTime.ty @!! go!"Swap")) (Val #i)) (Val #j))
      {{ RET #(); sl ↦* ((es.set (sint.nat i) b).set (sint.nat j) a) }} := by
  intro sl es i j a b hi hj ha hb
  wp_start as Hs
  wp_auto
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  have hil : sint.Z i < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    word
  have hjl : sint.Z j < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    word
  rw [ite_eq_left ⟨hi, hil⟩]
  wp_auto
  rw [ite_eq_left ⟨hj, hjl⟩]
  wp_auto
  rw [ite_eq_left ⟨hj, hjl⟩]
  wp_apply wp_load_slice_index sl (sint.Z j) es (DFrac.own 1) b hj $$ [Hs] as Hs
  · iframe; ipureintro; exact hb
  rw [ite_eq_left ⟨hi, hil⟩]
  wp_apply wp_load_slice_index sl (sint.Z i) es (DFrac.own 1) a hi $$ [Hs] as Hs
  · iframe; ipureintro; exact ha
  have hil' : sint.Z i < es.length := by word
  have hjl' : sint.Z j < (es.set (sint.nat i) b).length := by simp; word
  wp_apply wp_store_slice_index sl (sint.Z i) es b $$ [Hs] as Hs
  · iframe; ipureintro; exact ⟨hi, hil'⟩
  wp_apply wp_store_slice_index sl (sint.Z j) _ a $$ [Hs] as Hs
  · iframe; ipureintro; exact ⟨hj, hjl'⟩
  iapply HΦ
  iexact Hs

/-- `byTime.Less(i, j)` is `entryLt` of the two entries. -/
theorem byTime.Less.wp_proof :
    ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (i j : w64) (a b : entry),
      0 ≤ sint.Z i → 0 ≤ sint.Z j → es[sint.nat i]? = some a → es[sint.nat j]? = some b →
      {{ (sl ↦*{dq} es : IProp GF) }}
        (App (App (Val (sl @!! byTime.ty @!! go!"Less")) (Val #i)) (Val #j))
      {{ RET #(entryLt a b); sl ↦*{dq} es }} := by
  intro sl es dq i j a b hi hj ha hb
  wp_start as Hs
  wp_auto
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  have hil : sint.Z i < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    word
  have hjl : sint.Z j < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    word
  rw [ite_eq_left ⟨hi, hil⟩]
  icases entry_time_acc sl es dq i a hi ha $$ Hs with ⟨Ht, Hclose⟩
  wp_auto
  ihave Hs := Hclose $$ Ht
  rw [ite_eq_left ⟨hj, hjl⟩]
  icases entry_time_acc sl es dq j b hj hb $$ Hs with ⟨Ht, Hclose⟩
  wp_auto
  ihave Hs := Hclose $$ Ht
  wp_if_destruct
  · -- equal times; the body is the call-before-return test
    have heq : a.time' = b.time' := Hif
    rw [ite_eq_left ⟨hi, hil⟩]
    icases entry_kind_acc sl es dq i a hi ha $$ Hs with ⟨Hk, Hclose⟩
    wp_auto
    ihave Hs := Hclose $$ Hk
    wp_if_destruct
    · have hcall : a.kind' = false := by simpa using Hif
      rw [ite_eq_left ⟨hj, hjl⟩]
      icases entry_kind_acc sl es dq j b hj hb $$ Hs with ⟨Hk, Hclose⟩
      wp_auto
      ihave Hs := Hclose $$ Hk
      wp_if_destruct
      · have hret : b.kind' = true := by simpa using Hif
        have : entryLt a b = true := by
          unfold entryLt
          rw [ite_eq_left heq]
          simp [hcall, hret]
        rw [this]
        iapply HΦ
        iexact Hs
      · have : entryLt a b = false := by
          unfold entryLt
          rw [ite_eq_left heq]
          simp [hcall]
          simpa using Hif
        rw [this]
        iapply HΦ
        iexact Hs
    · have hnot : a.kind' ≠ false := by simpa using Hif
      have : entryLt a b = false := by
        unfold entryLt
        rw [ite_eq_left heq]
        cases hk : a.kind' <;> simp_all
      rw [this]
      iapply HΦ
      iexact Hs
  · -- different times: return the signed comparison
    have hneq : a.time' ≠ b.time' := Hif
    rw [ite_eq_left ⟨hi, hil⟩]
    icases entry_time_acc sl es dq i a hi ha $$ Hs with ⟨Ht, Hclose⟩
    wp_auto
    ihave Hs := Hclose $$ Ht
    rw [ite_eq_left ⟨hj, hjl⟩]
    icases entry_time_acc sl es dq j b hj hb $$ Hs with ⟨Ht, Hclose⟩
    wp_auto
    ihave Hs := Hclose $$ Ht
    have : entryLt a b = decide (sint.Z a.time' < sint.Z b.time') := by
      unfold entryLt
      rw [ite_eq_right hneq]
    rw [this]
    iapply HΦ
    iexact Hs

/-- `byTime` over `sl` is a sorter by `entryLt`. -/
theorem byTime_sorter (sl : GoSlice) :
    ⊢ sort.isSorter (E := entry) ⟨byTime.ty, #sl⟩ (fun (es : List entry) => (sl ↦* es : IProp GF))
        (fun a b => entryLt a b = true) := by
  unfold sort.isSorter
  isplitr
  · iintro !> %l
    iapply (byTime.Len.wp_proof sl l (DFrac.own 1))
  isplitr
  · iintro !> %l %i %j %a %b %H
    obtain ⟨hi, hj, ha, hb⟩ := H
    iintro !> %Φ' Hl HΦ'
    wp_apply (byTime.Less.wp_proof sl l (DFrac.own 1) i j a b hi hj ha hb) $$ Hl as Hl
    iapply HΦ'
    iframe
    ipureintro
    simp
  · iintro !> %l %i %j %a %b %H
    obtain ⟨hi, hj, ha, hb⟩ := H
    iintro !> %Φ' Hl HΦ'
    wp_apply (byTime.Swap.wp_proof sl l i j a b hi hj ha hb) $$ Hl as Hl
    iapply HΦ'
    iexact Hl

/-- `makeEntries` returns the entries of the history. `HistOk` gives
`ops.length < 2^60`, so the `2 * length` entries are within `sort.Sort`'s
`2^62` bound. The sortedness `sort.Sort` returns is kept and passed to
`entriesFor_of_sorted`. -/
theorem makeEntries_wp : makeEntries.spec (GF := GF) (hG := hG) := by
  intro sl ops dq hok
  have hlen : ops.length ≤ 2 ^ 61 := by
    have := hok.1
    omega
  wp_start as Hs
  wp_auto
  ihave %Hslen := ownSlice_len _ _ _ $$ Hs
  have hnil : (zero_val GoSlice : GoSlice) = slice.nil := rfl
  ihave Hnil : ((slice.nil : GoSlice) ↦* ([] : List entry) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap entry slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  ihave HI : (∃ (n : w64) (s' : GoSlice) (x : Operation),
      "i" ∷ i_ptr ↦ n ∗
      "entries" ∷ entries_ptr ↦ s' ∗
      "id" ∷ id_ptr ↦ n ∗
      "elem" ∷ elem_ptr ↦ x ∗
      "He" ∷ s' ↦* rawEntries (ops.take (sint.nat n)) ∗
      "Hcap" ∷ ownSliceCap entry s' (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ops.length : Int)⌝ : IProp GF) $$
        [i entries id elem Hnil Hcap]
  · iexists (W64 0), slice.nil, (zero_val Operation)
    simp only [named, show sint.nat (W64 0) = 0 from rfl, List.take_zero, rawEntries_nil]
    iframe
    ipureintro
    constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.nat n < ops.length := by word
    obtain ⟨o, Ho⟩ : ∃ o, ops[sint.nat n]? = some o := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) ops dq o Hn.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Ho
    have hW : W64 (sint.nat n) = n := by word
    let callE : entry := entry.mk false o.Input' n o.Call' o.ClientId' o.Metadata'
    let retE : entry := entry.mk true o.Output' n o.Return' o.ClientId' o.Metadata'
    have hpair : rawPair (sint.nat n) o = [callE, retE] := by
      unfold rawPair callE retE
      rw [hW]
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType entry.ty))))
      (Val (LiteralValueV _)))
    iapply (wp_slice_literal (V := entry) (t := entry.ty) [callE] _)
    wp_pures
    isplitl []
    · ipureintro; rfl
    · iintro %one ⟨Hone, -⟩
      wp_apply (wp_slice_append (V := entry) (t := entry.ty) s' _ (slice.mk one _ _) [callE]
        (DFrac.own 1)) $$ [He Hcap Hone] as %s3 ⟨He, Hcap, -⟩
      · iframe
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType entry.ty))))
        (Val (LiteralValueV _)))
      iapply (wp_slice_literal (V := entry) (t := entry.ty) [retE] _)
      wp_pures
      isplitl []
      · ipureintro; rfl
      · iintro %one2 ⟨Hone2, -⟩
        wp_apply (wp_slice_append (V := entry) (t := entry.ty) s3 _ (slice.mk one2 _ _) [retE]
          (DFrac.own 1)) $$ [He Hcap Hone2] as %s5 ⟨He, Hcap, -⟩
        · iframe
        wp_for_post
        have Htake : ops.take (sint.nat (n + W64 1)) = ops.take (sint.nat n) ++ [o] := by
          rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word,
            List.take_succ_eq_append_getElem Hlt]
          have ho : ops[sint.nat n] = o := by
            have hsome : ops[sint.nat n]? = some (ops[sint.nat n]) := List.getElem?_eq_getElem Hlt
            rw [Ho] at hsome
            exact Option.some.inj hsome.symm
          simp [ho]
        have Htl : (ops.take (sint.nat n)).length = sint.nat n := by
          rw [List.length_take]; omega
        iframe
        iexists n + W64 1, s5, o
        simp only [named, Htake, rawEntries_snoc, Htl, hpair, List.append_assoc,
          List.singleton_append]
        -- rawPair is [call, ret]; appending those two matches rawEntries_snoc
        iframe
        ipureintro
        constructor <;> word
  · have Hn' : sint.nat n = ops.length := by word
    have htake : ops.take (sint.nat n) = ops := by rw [Hn', List.take_length]
    rw [htake]
    have hbound : (rawEntries ops).length ≤ 2 ^ 62 := by
      rw [rawEntries_length]
      omega
    ihave #Hsrt : sort.isSorter (E := entry) ⟨byTime.ty, #s'⟩
        (fun (es : List entry) => (s' ↦* es : IProp GF))
        (fun a b => entryLt a b = true) $$ []
    · iapply (byTime_sorter (GF := GF) (hG := hG) s')
    wp_bind (App (Val #(functions sort.«Sort» [])) _)
    wp_apply (sort.wp_Sort (E := entry) ⟨byTime.ty, #s'⟩
        (fun (es : List entry) => (s' ↦* es : IProp GF))
        (fun a b => entryLt a b = true) entryLt_swo (rawEntries ops)) $$ [He] as %es
        ⟨He, %Hperm, %Hsorted⟩
    · iframe He
      iframe #
      ipureintro
      exact hbound
    iapply HΦ
    iexists es
    iframe He Hs
    ipureintro
    refine entriesFor_of_sorted hok Hperm ?_
    intro i j a b hi hj hij
    have hnot := Hsorted i j a b hi hj hij
    cases hb : entryLt b a
    · rfl
    · exact absurd hb hnot

theorem makeEntries.wp_proof : makeEntries.spec (GF := GF) (hG := hG) :=
  makeEntries_wp

end wp

end github_com.anishathalye.porcupine
end Perennial
