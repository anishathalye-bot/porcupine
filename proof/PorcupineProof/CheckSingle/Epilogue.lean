/-
The empty-history epilogue of `checkSingle`.

When `head.next` is nil, the linked entry list is empty. The search returns
`true`. That is `checkSingle_exit_iff`'s true exit: `sound_done` (through
`exit_iff`) says an empty remainder under `Sound` is a linearization, and the
`inv_fail` exit does not arise because there is no return left in the remainder.

`Sound` is not a separate assumption. An empty entry list and `Inv` already
force an empty stack, the initial state, and cursor `0`, which is `sound_init`.
The call and pop branches therefore only have to re-establish `Inv` (and
`linkedOk`) for this lemma to apply when they finish the list.
-/
module

public import PorcupineProof.Bridge
public import PorcupineProof.ListWp

@[expose] public section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Theory

variable [GooseExts]

/-- `chainHead ns = null`, and no node is itself a nil pointer, means `ns` is empty. -/
theorem chainHead_nil_of_nonnull {ns : List (Loc × entry × Loc)}
    (hnext : chainHead ns = null) (hnn : ∀ x ∈ ns, x.1 ≠ null) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons hd _ =>
    simp only [chainHead] at hnext
    exact absurd hnext (hnn hd (List.mem_cons.mpr (Or.inl rfl)))

/-- `linkedOk` on an empty node list is an empty entry list. -/
theorem linkedOk_nil {goes : List entry} {ns : List (Loc × entry × Loc)}
    (hok : linkedOk goes ns) (hns : ns = []) : goes = [] := by
  subst hns
  cases goes with
  | nil => rfl
  | cons _ _ =>
    unfold linkedOk at hok
    cases hok

omit [GooseExts] in
/-- An empty entry list leaves nothing to linearize, so `Inv` is the initial `Sound`. -/
theorem sound_of_inv_nil {σ α : Type} {M : SeqModel σ α} {h : List (Op α)}
    {fs : List (Frame σ)} {s : σ} {p : Nat} {cache : List ((Nat → Prop) × σ)}
    (hinv : Inv M h [] fs s p cache) :
    Sound M h [] fs s p ∧ fs = [] ∧ p = 0 ∧ s = M.init ∧ rem ([] : List Entry) (ids fs) = [] := by
  obtain ⟨hch, hfr, hpre, _⟩ := hinv
  have hfs : fs = [] := by
    cases fs with
    | nil => rfl
    | cons f fs =>
      have hget : (rem ([] : List Entry) (ids fs))[f.pos]? = some ⟨false, f.id⟩ := by
        unfold FramesOk at hfr
        exact hfr.2.2
      simp [rem] at hget
  subst hfs
  have hs0 : s = M.init := by simpa [Chain] using hch
  subst hs0
  have hp0 : p = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      obtain ⟨e, he, _⟩ := hpre 0 (Nat.zero_lt_succ _)
      simp [rem] at he
  subst hp0
  refine ⟨sound_init M h [], rfl, rfl, rfl, by simp [rem]⟩

/-- The epilogue's `true`, once `head.next` is nil.

`linkedOk` and `chainHead ns = null` are the pure content of `linked` with a nil
successor (nodes are not nil pointers). `Inv` is the search invariant the call
and pop branches re-establish. The returned boolean is `checkSingle_exit_iff`:
`true` iff a linearization exists. -/
theorem checkSingle_epilogue {σ α : Type} {M : SeqModel σ α} {h : List (Op α)}
    {goes : List entry} {ns : List (Loc × entry × Loc)}
    {fs : List (Frame σ)} {s : σ} {p : Nat} {cache : List ((Nat → Prop) × σ)}
    (hes : EntriesOk h (historyOf goes))
    (hok : linkedOk goes ns) (hnext : chainHead ns = null)
    (hnn : ∀ x ∈ ns, x.1 ≠ null)
    (hinv : Inv M h (historyOf goes) fs s p cache) :
    true = true ↔ Linearizable M h := by
  have hns : ns = [] := chainHead_nil_of_nonnull hnext hnn
  have hgoes : goes = [] := linkedOk_nil hok hns
  subst hgoes
  obtain ⟨hs, hfs, hp, hs0, hrem⟩ := sound_of_inv_nil (by simpa [historyOf] using hinv)
  subst hfs; subst hp; subst hs0
  exact checkSingle_exit_iff (goes := []) (by simpa [historyOf] using hes)
    (Or.inl ⟨rfl, [], M.init, 0, hs, by simpa [historyOf] using hrem⟩)

end github_com.anishathalye.porcupine
end Perennial
