/-
The entry and model bridge between the Go checker and `Theory`.

A Go `entry` is a call or a return (`kind`) of an operation (`id`). A Go `Model`
agrees with a `SeqModel` when its `Init` and `Step` read back as that model's
initial state and transition.
-/
module

public import PorcupineProof.Theory.Soundness
public import PorcupineProof.Code.github_com.anishathalye.porcupine

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Theory

variable [GooseExts]

/-- A Go entry, as the search's entry: a return when `kind` is `returnEntry`. -/
def theoryOf (e : entry) : Entry :=
  ⟨e.kind', uint.nat e.id'⟩

/-- The history the search walks, in the order `checkSingle` is given. -/
def historyOf (es : List entry) : List Entry :=
  es.map theoryOf

/-- How a Go `interface{}` state or value is read as the pure model. -/
structure ModelView (σ α : Type) where
  state : GoInterface → Option σ
  val : GoInterface → Option α

/-- `Step(state, input, output)` agrees with `M.step`: `ok` is whether the model
takes the step, and the returned state is that successor. -/
def ViewsStep {σ α : Type} (V : ModelView σ α) (M : SeqModel σ α)
    (goStep : GoInterface → GoInterface → GoInterface → Bool × GoInterface) : Prop :=
  ∀ (st inp out : GoInterface) (s : σ) (a : α) (ok : Bool) (st' : GoInterface),
    V.state st = some s →
    V.val inp = some a →
    goStep st inp out = (ok, st') →
    if ok then ∃ s', V.state st' = some s' ∧ M.step s a = some s'
    else M.step s a = none

theorem viewsStep_ok {σ α : Type} {V : ModelView σ α} {M : SeqModel σ α}
    {goStep : GoInterface → GoInterface → GoInterface → Bool × GoInterface}
    {st inp out st' : GoInterface} {s : σ} {a : α}
    (h : ViewsStep V M goStep) (hst : V.state st = some s) (hin : V.val inp = some a)
    (hgo : goStep st inp out = (true, st')) :
    ∃ s', V.state st' = some s' ∧ M.step s a = some s' := by
  have := h st inp out s a true st' hst hin hgo
  simpa using this

theorem viewsStep_no {σ α : Type} {V : ModelView σ α} {M : SeqModel σ α}
    {goStep : GoInterface → GoInterface → GoInterface → Bool × GoInterface}
    {st inp out st' : GoInterface} {s : σ} {a : α}
    (h : ViewsStep V M goStep) (hst : V.state st = some s) (hin : V.val inp = some a)
    (hgo : goStep st inp out = (false, st')) :
    M.step s a = none := by
  have := h st inp out s a false st' hst hin hgo
  simpa using this

/-- `checkSingle`'s two exits, read on the Go history: `true` iff a linearization
exists. `true` is the empty remainder (`sound_done`); `false` is a return on the
empty stack (`inv_fail`). -/
theorem checkSingle_exit_iff {σ α : Type} {M : SeqModel σ α} {h : List (Op α)}
    {goes : List entry} {b : Bool}
    (hes : EntriesOk h (historyOf goes))
    (hcase :
      (b = true ∧ ∃ fs s p, Sound M h (historyOf goes) fs s p ∧
        rem (historyOf goes) (ids fs) = []) ∨
      (b = false ∧ ∃ s p cache e, Inv M h (historyOf goes) [] s p cache ∧
        (rem (historyOf goes) [])[p]? = some e ∧ e.isRet = true)) :
    b = true ↔ Linearizable M h :=
  exit_iff hes hcase

end github_com.anishathalye.porcupine
end Perennial
