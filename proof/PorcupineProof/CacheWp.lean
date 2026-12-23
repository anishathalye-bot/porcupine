/-
Weakest preconditions for the checker's cache helpers.

`cacheKey` is the bitset hash, xor the model's `Hash` when that closure is not nil.
`cacheContains` walks the bucket and asks `equal` and `Equal`.
-/
module

public import PorcupineProof.BitsetWp
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto
public import Perennial.Std.ListLen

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
variable {σ : Type}

/-- What `Hash(state)` returns. The representation comes back unchanged. -/
abbrev hashCall (rep : Nat → GoInterface → σ → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (k : Nat) (v : GoInterface) (s : σ),
    {{ rep k v s }}
      (App (Val #f) (Val #v))
    {{ (x : w64), RET #x; rep k v s }})

/-- `Hash` is nil, or it is a closure `hashCall` describes. -/
abbrev modelHash (rep : Nat → GoInterface → σ → IProp GF) (m : Model) : IProp GF :=
  iprop(⌜m.Hash' = func.nil⌝ ∨ hashCall rep m.Hash')

/-- `cacheKey` returns the bitset hash, xor `Hash(state)` when `Hash` is not nil.
When `Hash` is nil the result is exactly `bsHash`. -/
abbrev cacheKey.spec : Prop :=
  ∀ (rep : Nat → GoInterface → σ → IProp GF) (m : Model) (lin : GoSlice) (ws : List w64)
    (dq : DFrac) (k : Nat) (st : GoInterface) (t : σ),
    {{ (modelHash rep m ∗ lin ↦*{dq} ws ∗ rep k st t : IProp GF) }}
      (App (App (App (Val (@! cacheKey)) (Val #m)) (Val #lin)) (Val #st))
    {{ (h : w64), RET #h; lin ↦*{dq} ws ∗ rep k st t ∗ ⌜m.Hash' = func.nil → h = bsHash ws⌝ }}

theorem cacheKey.wp_proof : cacheKey.spec (GF := GF) (hG := hG) (σ := σ) :=
    fun rep m lin ws dq k st t => by
  wp_start as ⟨Hhash, Hlin, Hst⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply bitset.hash.wp_proof $$ [$Hlin] as Hlin
  icases Hhash with (%Hnil | Hc)
  · rw [Hnil]
    wp_if_destruct
    · iapply HΦ
      iframe
      ipureintro
      intro _
      rfl
    · iapply HΦ
      iframe
      ipureintro
      intro _
      rfl
  · wp_if_destruct
    · iapply HΦ
      iframe
      ipureintro
      intro _
      rfl
    · wp_apply Hc $$ %k %st %t [$Hst] as %x Hst
      iapply HΦ
      iframe
      ipureintro
      intro hnil
      exact absurd hnil Hif

/-- What `Equal(a, b)` returns: `true` only for one abstract state. Both values come back. -/
abbrev equalCall (rep : Nat → GoInterface → σ → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (k j : Nat) (v w : GoInterface) (s t : σ),
    {{ rep k v s ∗ rep j w t }}
      (App (App (Val #f) (Val #v)) (Val #w))
    {{ (b : Bool), RET #b; rep k v s ∗ rep j w t ∗ ⌜b = true → s = t⌝ }})

instance equalCall_persistent (rep : Nat → GoInterface → σ → IProp GF) (f : GoFunc) :
    Persistent (equalCall rep f) := by
  unfold equalCall
  infer_instance

/-- One cache entry: the words of its bitset, and the state value they were stored with. -/
abbrev entryOwn (rep : Nat → GoInterface → σ → IProp GF) (P : List w64 → σ → Prop)
    (ce : cacheEntry) : IProp GF :=
  iprop(∃ (ws : List w64) (t : σ) (k : Nat),
    ce.linearized' ↦* ws ∗ rep k ce.state' t ∗ ⌜P ws t⌝)

/-- `cacheContains` is true only when some entry has the same words and `Equal`
agrees on the state. -/
abbrev cacheContains.spec : Prop :=
  ∀ (rep : Nat → GoInterface → σ → IProp GF) (P : List w64 → σ → Prop) (m : Model)
    (bk : GoSlice) (ces : List cacheEntry) (dqb : DFrac) (lin : GoSlice) (ws : List w64)
    (dq : DFrac) (k : Nat) (st : GoInterface) (t : σ),
    {{ (equalCall rep m.Equal' ∗ bk ↦*{dqb} ces ∗ ([∗list] ce ∈ ces, entryOwn rep P ce) ∗
        lin ↦*{dq} ws ∗ rep k st t : IProp GF) }}
      (App (App (App (App (Val (@! cacheContains)) (Val #m)) (Val #bk)) (Val #lin)) (Val #st))
    {{ (b : Bool), RET #b; bk ↦*{dqb} ces ∗ ([∗list] ce ∈ ces, entryOwn rep P ce) ∗
        lin ↦*{dq} ws ∗ rep k st t ∗ ⌜b = true → P ws t⌝ ∗ ⌜ces = [] → b = false⌝ }}

theorem cacheContains.wp_proof : cacheContains.spec (GF := GF) (hG := hG) (σ := σ) :=
    fun rep P m bk ces dqb lin ws dq k st t => by
  wp_start as ⟨#Heq, Hbk, Hces, Hlin, Hst⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbk
  wp_auto
  ihave HI : (∃ (i : w64) (e : cacheEntry),
      "i" ∷ i_ptr ↦ i ∗ "elem" ∷ elem_ptr ↦ e ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z bk.len⌝ : IProp GF) $$ [i elem]
  · iexists W64 0, _
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z bk.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ces (sint.nat i) as ce
    wp_apply wp_load_slice_index bk (sint.Z i) ces dqb ce Hi.1 $$ [Hbk] as Hbk
    · iframe; ipureintro; exact Hce_lookup
    ihave Hacc := (BigSepL.bigSepL_lookup_acc (Φ := fun _ ce => entryOwn rep P ce)
      Hce_lookup).1 $$ Hces
    icases Hacc with ⟨Hone, Hclose⟩
    icases Hone with ⟨%ws', %t', %k', Hws', Hrep', %HP⟩
    wp_method_call
    wp_call
    wp_auto
    wp_apply bitset.equal.wp_proof $$ [$Hlin $Hws'] as ⟨Hlin, Hws'⟩
    by_cases hw : ws = ws'
    · simp only [hw, bsEqual, decide_true]
      wp_auto
      wp_apply Heq $$ %k %k' %st %ce.state' %t %t' [$Hst $Hrep'] as %b ⟨Hst, Hrep', %Hb⟩
      have hset (l : List cacheEntry) (n : Nat) (hn : n < l.length) : l.set n l[n] = l := by
        induction l generalizing n with
        | nil => cases hn
        | cons head tail ih =>
          cases n with
          | zero => rfl
          | succ n =>
            simp only [List.set_cons_succ, List.getElem_cons_succ]
            exact congrArg (head :: ·) (ih n (by simpa using hn))
      have hsame : ces.set (sint.nat i) ce = ces := by
        obtain ⟨hi, hce⟩ := List.getElem?_eq_some_iff.mp Hce_lookup
        subst hce
        exact hset ces (sint.nat i) hi
      cases b
      · wp_auto
        ispecialize Hclose $$ %ce
        ihave Hback : entryOwn rep P ce $$ [Hws' Hrep']
        · iexists ws', t', k'
          iframe
          ipureintro; exact HP
        ihave Hces := Hclose $$ Hback
        simp only [hsame]
        wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        ipureintro; word
      · wp_auto
        ispecialize Hclose $$ %ce
        ihave Hback : entryOwn rep P ce $$ [Hws' Hrep']
        · iexists ws', t', k'
          iframe
          ipureintro; exact HP
        ihave Hces := Hclose $$ Hback
        simp only [hsame]
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        constructor
        · intro _
          rw [Hb rfl]
          exact HP
        · intro hnil
          subst hnil
          -- A hit loads an element, so the bucket is not empty.
          have := Hce_lookup
          simp at this
    · simp only [hw, bsEqual, decide_false]
      wp_auto
      have hset (l : List cacheEntry) (n : Nat) (hn : n < l.length) : l.set n l[n] = l := by
        induction l generalizing n with
        | nil => cases hn
        | cons head tail ih =>
          cases n with
          | zero => rfl
          | succ n =>
            simp only [List.set_cons_succ, List.getElem_cons_succ]
            exact congrArg (head :: ·) (ih n (by simpa using hn))
      have hsame : ces.set (sint.nat i) ce = ces := by
        obtain ⟨hi, hce⟩ := List.getElem?_eq_some_iff.mp Hce_lookup
        subst hce
        exact hset ces (sint.nat i) hi
      ispecialize Hclose $$ %ce
      ihave Hback : entryOwn rep P ce $$ [Hws' Hrep']
      · iexists ws', t', k'
        iframe
        ipureintro; exact HP
      ihave Hces := Hclose $$ Hback
      simp only [hsame]
      wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      ipureintro; word
  · iapply HΦ
    iframe
    ipureintro
    constructor
    · intro h
      cases h
    · intro hnil
      subst hnil
      rfl

end wp

end github_com.anishathalye.porcupine
end Perennial
