/-
Copyright (c) 2026 Upamanyu Sharma

Adapted from mit-pdos/etcd-grove
`Proof/github_com/anishathalye/porcupine/Soundness.lean` at
`25017256b9ed3589b6a41bf50cabf9fbcd78e354` (Holt). MIT license.

Soundness of the abstract search: an exit with the list empty is a linearization.
-/
module

public import PorcupineProof.Theory.Linearizability

@[expose] public section

namespace Perennial
namespace github_com.anishathalye.porcupine
namespace Theory

variable {σ α : Type}

/-- The entries before the cursor `p` in `rem es B` are calls. -/
def PrefixCalls (es : List Entry) (B : List Nat) (p : Nat) : Prop :=
  ∀ q, q < p → ∃ e, (rem es B)[q]? = some e ∧ e.isRet = false

/-- Each frame lifted a call at `pos` of the list below it, with only calls before it. -/
def FramesCalls (es : List Entry) : List (Frame σ) → Prop
  | [] => True
  | f :: fs => FramesCalls es fs ∧ (rem es (ids fs))[f.pos]? = some ⟨false, f.id⟩ ∧
      PrefixCalls es (ids fs) f.pos

/-- What survives every branch of the search, including after the context is done. -/
def Sound (M : SeqModel σ α) (h : List (Op α)) (es : List Entry) (fs : List (Frame σ)) (s : σ)
    (p : Nat) : Prop :=
  Chain M h fs s ∧ FramesCalls es fs ∧ PrefixCalls es (ids fs) p

theorem sound_init (M : SeqModel σ α) (h : List (Op α)) (es : List Entry) :
    Sound M h es [] M.init 0 :=
  ⟨rfl, trivial, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩

theorem prefixCalls_succ {es : List Entry} {B : List Nat} {p y : Nat}
    (hpre : PrefixCalls es B p) (hp : (rem es B)[p]? = some ⟨false, y⟩) :
    PrefixCalls es B (p + 1) := by
  intro q hq
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
  · exact hpre q hq
  · exact ⟨_, hp, rfl⟩

theorem sound_skip {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {fs : List (Frame σ)}
    {s : σ} {p y : Nat} (hs : Sound M h es fs s p) (hp : (rem es (ids fs))[p]? = some ⟨false, y⟩) :
    Sound M h es fs s (p + 1) :=
  ⟨hs.1, hs.2.1, prefixCalls_succ hs.2.2 hp⟩

theorem sound_push {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {fs : List (Frame σ)}
    {s : σ} {p y : Nat} {o : Op α} {t' : σ} (hs : Sound M h es fs s p)
    (hp : (rem es (ids fs))[p]? = some ⟨false, y⟩) (ho : h[y]? = some o)
    (hst : M.step s o.val = some t') :
    Sound M h es (⟨y, s, p⟩ :: fs) t' 0 :=
  ⟨⟨hs.1, o, ho, hst⟩, ⟨hs.2.1, hp, hs.2.2⟩, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩

theorem sound_pop {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {f : Frame σ}
    {fs : List (Frame σ)} {s : σ} {p : Nat} (hs : Sound M h es (f :: fs) s p) :
    Sound M h es fs f.pre (f.pos + 1) :=
  ⟨hs.1.1, hs.2.1.1, prefixCalls_succ hs.2.1.2.2 hs.2.1.2.1⟩

theorem run_append (M : SeqModel σ α) :
    ∀ (s : σ) (l1 l2 : List α), run M s (l1 ++ l2) = (run M s l1).bind (fun t => run M t l2)
  | _, [], _ => rfl
  | s, a :: l1, l2 => by
    cases hst : M.step s a with
    | none => simp [run, hst]
    | some s' => simp only [List.cons_append, run, hst]; exact run_append M s' l1 l2

theorem chain_run {M : SeqModel σ α} {h : List (Op α)} :
    ∀ {fs : List (Frame σ)} {s : σ}, Chain M h fs s → run M M.init (vals h (ids fs).reverse) = some s
  | [], _, hc => by simp only [Chain] at hc; subst hc; rfl
  | f :: fs, _, ⟨hc, o, ho, hst⟩ => by
    have hv : vals h (ids (f :: fs)).reverse = vals h (ids fs).reverse ++ [o.val] := by
      simp [ids, vals, List.filterMap_append, ho]
    rw [hv, run_append, chain_run hc]
    simp [run, hst]

theorem framesCalls_nodup {es : List Entry} :
    ∀ {fs : List (Frame σ)}, FramesCalls es fs → (ids fs).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, ⟨hfr, hpos, _⟩ => List.nodup_cons.mpr ⟨rem_get_not_mem hpos, framesCalls_nodup hfr⟩

theorem framesCalls_lt {h : List (Op α)} {es : List Entry} (hes : EntriesOk h es) :
    ∀ {fs : List (Frame σ)}, FramesCalls es fs → ∀ i ∈ ids fs, i < h.length
  | [], _, i, hi => by simp [ids] at hi
  | g :: gs, ⟨hfr, hpos, _⟩, i, hi => by
    rcases (show i = g.id ∨ i ∈ ids gs by simpa [ids] using hi) with rfl | hi
    · exact (hes.2.1 _).mp (rem_get_mem hpos)
    · exact framesCalls_lt hes hfr i hi

theorem framesCalls_not_prec {h : List (Op α)} {es : List Entry} (hes : EntriesOk h es) :
    ∀ {fs : List (Frame σ)}, FramesCalls es fs → ∀ y, y ∉ ids fs → y < h.length →
      ∀ b ∈ ids fs, ¬ Prec h y b
  | [], _, _, _, _, b, hb => by simp [ids] at hb
  | g :: gs, ⟨hfr, hpos, hpre⟩, y, hy, hyl, b, hb => by
    have hy' : y ∉ ids gs := fun h' => hy (by simp only [ids, List.map_cons, List.mem_cons] at h' ⊢; exact Or.inr h')
    rcases (show b = g.id ∨ b ∈ ids gs by simpa [ids] using hb) with rfl | hb
    · have hmem : (⟨true, y⟩ : Entry) ∈ rem es (ids gs) := mem_rem ((hes.2.1 _).mpr hyl) hy'
      obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hmem
      have hq' : (rem es (ids gs))[q]? = some ⟨true, y⟩ := by rw [List.getElem?_eq_getElem hq, hqe]
      rintro ⟨oy, ob, hoy, hob, hlt⟩
      rcases Nat.lt_trichotomy q g.pos with h1 | h1 | h1
      · obtain ⟨e, he, hret⟩ := hpre q h1
        rw [hq'] at he; cases he; cases hret
      · subst h1; rw [hq'] at hpos; cases hpos
      · apply rem_not_less hes h1 hpos hq'
        left
        simp [timeOf, hoy, hob, hlt]
    · exact framesCalls_not_prec hes hfr y hy' hyl b hb

theorem framesCalls_pairwise {h : List (Op α)} {es : List Entry} (hes : EntriesOk h es) :
    ∀ {fs : List (Frame σ)}, FramesCalls es fs → (ids fs).Pairwise (fun a b => ¬ Prec h a b)
  | [], _ => List.Pairwise.nil
  | g :: gs, ⟨hfr, hpos, _⟩ =>
    List.pairwise_cons.mpr ⟨fun b hb => framesCalls_not_prec hes hfr g.id (rem_get_not_mem hpos)
      ((hes.2.1 _).mp (rem_get_mem hpos)) b hb, framesCalls_pairwise hes (fs := gs) hfr⟩

theorem sound_done_lin {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {fs : List (Frame σ)}
    {s : σ} {p : Nat} (hes : EntriesOk h es) (hs : Sound M h es fs s p)
    (hrem : rem es (ids fs) = []) : IsLinearization M h (ids fs).reverse := by
  obtain ⟨hch, hfr, -⟩ := hs
  refine ⟨List.pairwise_reverse.mpr ((framesCalls_nodup hfr).imp fun hne heq => hne heq.symm), fun k => ?_, ?_,
    List.pairwise_reverse.mpr (framesCalls_pairwise hes hfr)⟩
  · rw [List.mem_reverse]
    constructor
    · intro hk; exact ⟨framesCalls_lt hes hfr k hk, fun h => h⟩
    · rintro ⟨hk, -⟩
      refine Classical.byContradiction fun hn => ?_
      have := mem_rem (B := ids fs) ((hes.2.1 ⟨false, k⟩).mpr hk) hn
      rw [hrem] at this; simp at this
  · rw [chain_run hch]; rfl

theorem sound_done {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {fs : List (Frame σ)}
    {s : σ} {p : Nat} (hes : EntriesOk h es) (hs : Sound M h es fs s p)
    (hrem : rem es (ids fs) = []) : Linearizable M h :=
  linearizable_of_isLinearization (sound_done_lin hes hs hrem)

/-- The two exits of the search. `true` is the empty list (a linearization). `false` is a
return with an empty stack (not linearizable, `inv_fail`). -/
theorem exit_iff {M : SeqModel σ α} {h : List (Op α)} {es : List Entry} {b : Bool}
    (hes : EntriesOk h es)
    (hcase :
      (b = true ∧ ∃ fs s p, Sound M h es fs s p ∧ rem es (ids fs) = []) ∨
      (b = false ∧ ∃ s p cache e, Inv M h es [] s p cache ∧
        (rem es [])[p]? = some e ∧ e.isRet = true)) :
    b = true ↔ Linearizable M h := by
  rcases hcase with ⟨rfl, fs, s, p, hs, hrem⟩ | ⟨rfl, s, p, cache, e, hinv, hp, hret⟩
  · exact ⟨fun _ => sound_done hes hs hrem, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun hl => absurd hl (inv_fail hes hinv hp hret)⟩

end Theory
end github_com.anishathalye.porcupine
end Perennial
