/-
Weakest preconditions for the bitset operations.

`bitsetIndex`, `set`, `clear`, `hash`, and `equal` follow
`time.Duration.Abs.wp_proof` (`wp_start`, then `wp_auto`). `clone` is the
allocating copy (`wp_slice_make2`, `wp_slice_copy`), in the shape of
`slices.Clone`. The local Go context is the one from `HeapGS`; a second
`GoLocalContext` makes `GoZeroVal` steps fail to synthesize.
-/
module

public import PorcupineProof.Bitset
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto
public import Perennial.Std.ListLen
public import Perennial.Proof.context.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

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

/-- `bitsetIndex(pos)` is `(pos / 64, pos % 64)`. -/
abbrev bitsetIndex.spec : Prop :=
  ∀ (pos : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! bitsetIndex)) (Val #pos))
    {{ RET (PairV #(pos / W64 64) #(pos % W64 64)); True }}

theorem bitsetIndex.wp_proof : bitsetIndex.spec (GF := GF) (hG := hG) := by
  intro pos
  wp_start
  wp_auto
  wp_end

/-- `b.set(pos)` writes bit `pos` (`bsSet`) and returns `b`. The word must exist. -/
abbrev bitset.set.spec : Prop :=
  ∀ (b : GoSlice) (ws : List w64) (pos : w64),
    uint.nat pos / 64 < ws.length →
    {{ (b ↦* ws : IProp GF) }}
      (App (Val (b @!! bitset.ty @!! go!"set")) (Val #pos))
    {{ RET #b; b ↦* bsSet ws pos }}

theorem bitset.set.wp_proof : bitset.set.spec (GF := GF) (hG := hG) := fun b ws pos hpos => by
  wp_start as Hb
  wp_auto
  wp_apply bitsetIndex.wp_proof
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  have hidx : sint.Z (pos / W64 64) = (uint.nat pos / 64 : Nat) := by word
  have Hb' : 0 ≤ sint.Z (pos / W64 64) ∧ sint.Z (pos / W64 64) < sint.Z b.len := by word
  simp only [Hb', and_self, ↓reduceIte]
  wp_auto
  simp only [Hb', and_self, ↓reduceIte]
  list_elem ws (uint.nat pos / 64) as w
  wp_apply wp_load_slice_index b (sint.Z (pos / W64 64)) ws _ w (by word) $$ [Hb] with Hb
  · iframe; ipureintro; rw [hidx]; simpa only [Int.toNat_natCast] using Hw_lookup
  wp_load
  wp_pures
  wp_apply wp_store_slice_index $$ [Hb] as Hb
  · iframe; ipureintro; word
  wp_auto
  rw [hidx, Int.toNat_natCast]
  have hw : ws.getD (uint.nat pos / 64) 0 = w := by
    simp [List.getD_eq_getElem?_getD, Hw_lookup]
  iapply HΦ
  unfold bsSet
  rw [hw]
  iexact Hb

/-- `b.clear(pos)` clears bit `pos` (`bsClear`) and returns `b`. The word must exist. -/
abbrev bitset.clear.spec : Prop :=
  ∀ (b : GoSlice) (ws : List w64) (pos : w64),
    uint.nat pos / 64 < ws.length →
    {{ (b ↦* ws : IProp GF) }}
      (App (Val (b @!! bitset.ty @!! go!"clear")) (Val #pos))
    {{ RET #b; b ↦* bsClear ws pos }}

theorem bitset.clear.wp_proof : bitset.clear.spec (GF := GF) (hG := hG) := fun b ws pos hpos => by
  wp_start as Hb
  wp_auto
  wp_apply bitsetIndex.wp_proof
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  have hidx : sint.Z (pos / W64 64) = (uint.nat pos / 64 : Nat) := by word
  have Hb' : 0 ≤ sint.Z (pos / W64 64) ∧ sint.Z (pos / W64 64) < sint.Z b.len := by word
  simp only [Hb', and_self, ↓reduceIte]
  wp_auto
  simp only [Hb', and_self, ↓reduceIte]
  list_elem ws (uint.nat pos / 64) as w
  wp_apply wp_load_slice_index b (sint.Z (pos / W64 64)) ws _ w (by word) $$ [Hb] with Hb
  · iframe; ipureintro; rw [hidx]; simpa only [Int.toNat_natCast] using Hw_lookup
  wp_load
  wp_pures
  wp_apply wp_store_slice_index $$ [Hb] as Hb
  · iframe; ipureintro; word
  wp_auto
  rw [hidx, Int.toNat_natCast]
  have hw : ws.getD (uint.nat pos / 64) 0 = w := by
    simp [List.getD_eq_getElem?_getD, Hw_lookup]
  iapply HΦ
  unfold bsClear
  rw [hw]
  iexact Hb

/-- `b.clone()` returns a fresh slice with the same words. -/
abbrev bitset.clone.spec : Prop :=
  ∀ (b : GoSlice) (ws : List w64) (dq : DFrac),
    {{ (b ↦*{dq} ws : IProp GF) }}
      (App (Val (b @!! bitset.ty @!! go!"clone")) (Val #()))
    {{ (b' : GoSlice), RET #b'; b ↦*{dq} ws ∗ b' ↦* bsClone ws }}

theorem bitset.clone.wp_proof : bitset.clone.spec (GF := GF) (hG := hG) := fun b ws dq => by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_apply wp_slice_make2 $$ [] as %sl ⟨Hsl, -⟩
  · ipureintro; word
  wp_apply wp_slice_copy $$ [Hsl Hb] as %k ⟨%Hk, Hsl, Hb⟩
  · iframe
  wp_auto
  iapply HΦ
  rw [bsClone, List.length_replicate, ← Hlen.1, List.take_length, List.drop_of_length_le (by simp),
    List.append_nil]
  iframe

/-- `b.hash()` is `bsHash` of the words. -/
abbrev bitset.hash.spec : Prop :=
  ∀ (b : GoSlice) (ws : List w64) (dq : DFrac),
    {{ (b ↦*{dq} ws : IProp GF) }}
      (App (Val (b @!! bitset.ty @!! go!"hash")) (Val #()))
    {{ RET #(bsHash ws); b ↦*{dq} ws }}

theorem bitset.hash.wp_proof : bitset.hash.spec (GF := GF) (hG := hG) := fun b ws dq => by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  ihave HI : (∃ (i hv x : w64),
      "i" ∷ i_ptr ↦ i ∗ "h" ∷ h_ptr ↦ hv ∗ "v" ∷ v_ptr ↦ x ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b.len ∧
        hv = (ws.take (sint.nat i)).foldl bsHashStep (W64 0)⌝ : IProp GF) $$ [i h v]
  · iexists W64 0, W64 0, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ws (sint.nat i) as w
    wp_apply wp_load_slice_index b (sint.Z i) ws dq w Hi.1 $$ [Hb] as Hb
    · iframe; ipureintro; exact Hw_lookup
    wp_for_post
    iframe
    iexists i + W64 1, bsHashStep hv w, _
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one]
    simp [Hw_lookup, List.foldl_append, List.foldl_cons, List.foldl_nil, Hi.2.2]
  · rw [Hi.2.2]
    have hi : sint.nat i = ws.length := by rw [Hlen.1]; word
    rw [hi, List.take_length, bsHash]
    iapply HΦ
    iframe

/-- `b.equal(b2)` is `bsEqual` of the two word lists. -/
abbrev bitset.equal.spec : Prop :=
  ∀ (b : GoSlice) (ws : List w64) (dq : DFrac) (b2 : GoSlice) (ws2 : List w64) (dq2 : DFrac),
    {{ (b ↦*{dq} ws ∗ b2 ↦*{dq2} ws2 : IProp GF) }}
      (App (Val (b @!! bitset.ty @!! go!"equal")) (Val #b2))
    {{ RET #(bsEqual ws ws2); b ↦*{dq} ws ∗ b2 ↦*{dq2} ws2 }}

theorem bitset.equal.wp_proof : bitset.equal.spec (GF := GF) (hG := hG) :=
    fun b ws dq b2 ws2 dq2 => by
  wp_start as ⟨Hb, Hb2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hb2
  wp_auto
  wp_if_destruct
  · rename_i iu_ptr
    have Heq := Hif
    irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
    ihave HI : (∃ (i j : w64),
        "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b.len ∧
          ws.take (sint.nat i) = ws2.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu]
    · iexists W64 0, _
      iframe
      ipureintro; refine ⟨by word, by word, rfl⟩
    wp_for HI
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.len := ⟨Hi.1, Hif⟩
      have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b2.len := by rw [← Heq]; exact Hb'
      simp only [Hb', _root_.and_self, ↓reduceIte]
      list_elem ws (sint.nat i) as w
      list_elem ws2 (sint.nat i) as w2
      wp_apply wp_load_slice_index b (sint.Z i) ws dq w Hi.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact Hw_lookup
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index b (sint.Z i) ws dq w Hi.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact Hw_lookup
      simp only [Hb2', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index b2 (sint.Z i) ws2 dq2 w2 Hi.1 $$ [Hb2] as Hb2
      · iframe; ipureintro; exact Hw2_lookup
      wp_if_destruct
      · wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, List.take_add_one,
          Hi.2.2, Hw_lookup, Hw2_lookup, ‹w = w2›]
      · wp_for_post
        have hne : ws ≠ ws2 := fun h => ‹¬ w = w2› (by subst h; rw [Hw_lookup] at Hw2_lookup; cases Hw2_lookup; rfl)
        unfold bsEqual
        rw [show decide (ws = ws2) = false from decide_eq_false hne]
        iapply HΦ
        iframe
    · have h1 : ws.length = sint.nat i := by word
      have h2 : ws2.length = sint.nat i := by rw [Hlen2.1, ← Heq]; word
      have heq : ws = ws2 := by
        have := Hi.2.2
        rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
      unfold bsEqual
      rw [show decide (ws = ws2) = true from decide_eq_true heq]
      iapply HΦ
      iframe
  · have hne : ws ≠ ws2 := fun h => Hif (by subst h; word)
    unfold bsEqual
    rw [show decide (ws = ws2) = false from decide_eq_false hne]
    iapply HΦ
    iframe

/-- `newBitset(bits)` is `bsChunks` zero words. -/
abbrev newBitset.spec : Prop :=
  ∀ (bits : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! newBitset)) (Val #bits))
    {{ (b : GoSlice), RET #b;
        b ↦* List.replicate (bsChunks (uint.nat bits)) (W64 0) ∗
          ownSliceCap w64 b (DFrac.own 1) }}

theorem newBitset.wp_proof : newBitset.spec (GF := GF) (hG := hG) := fun bits => by
  wp_start
  wp_auto
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_if_destruct
  · wp_pures
    wp_bind
    wp_apply (wp_slice_make2 (V := w64) (bits / W64 64 + W64 0)) $$ [] as %b ⟨Hb, Hcap⟩
    · ipureintro; word
    rw [returnVal_unseal]
    dsimp only [returnValDef]
    wp_pures
    wp_load
    iapply HΦ
    have hchunks : sint.nat (bits / W64 64 + W64 0) = bsChunks (uint.nat bits) := by
      have hmod : uint.nat bits % 64 = 0 := by
        simp only [uint.nat]
        word
      unfold bsChunks
      simp only [hmod, ite_true, Nat.add_zero, uint.nat]
      word
    have hz : zero_val w64 = W64 0 := by with_unfolding_all rfl
    rw [hchunks, hz]
    iframe
  · wp_pures
    wp_bind
    wp_apply (wp_slice_make2 (V := w64) (bits / W64 64 + W64 1)) $$ [] as %b ⟨Hb, Hcap⟩
    · ipureintro; word
    rw [returnVal_unseal]
    dsimp only [returnValDef]
    wp_pures
    wp_load
    iapply HΦ
    have hchunks : sint.nat (bits / W64 64 + W64 1) = bsChunks (uint.nat bits) := by
      unfold bsChunks
      simp only [uint.nat]
      have hmod : uint.nat bits % 64 ≠ 0 := by
        intro h
        apply Hif
        word
      simp only [hmod, ite_false]
      word
    have hz : zero_val w64 = W64 0 := by with_unfolding_all rfl
    rw [hchunks, hz]
    iframe

end wp

end github_com.anishathalye.porcupine
end Perennial
