/-
Weakest preconditions for the checker's linked-list helpers.

`insertBefore` is specified for the two cases `makeLinkedEntries` and
`checkSingle` use: `mark` is nil, or it is the first node (`prev` is nil).
-/
module

public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto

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

/-- `insertBefore(n, mark)` links `n` in front of `mark` when `mark` is nil or
first, and returns `n`. -/
abbrev insertBefore.spec : Prop :=
  ∀ (n : Loc) (vn : node) (mark : Loc) (vm : node),
    {{ (n ↦ vn ∗ (⌜mark = null⌝ ∨ mark ↦ vm ∗ ⌜vm.prev' = null⌝) : IProp GF) }}
      (App (App (Val (@! insertBefore)) (Val #n)) (Val #mark))
    {{ RET #n; (⌜mark = null⌝ ∗ n ↦ vn) ∨
        (n ↦ ({ vn with next' := mark } : node) ∗ mark ↦ ({ vm with prev' := n } : node)) }}

theorem insertBefore.wp_proof : insertBefore.spec (GF := GF) (hG := hG) :=
    fun n vn mark vm => by
  wp_start as ⟨Hn, (%Hnil | ⟨Hm, %Hprev⟩)⟩
  · subst Hnil
    wp_auto
    iapply HΦ
    ileft
    iframe
    ipureintro; rfl
  · ihave %Hmnn := typedPointsto_not_null _ _ _ $$ Hm
    wp_func_call
    wp_call
    wp_auto
    simp only [Hmnn, _root_.decide_false, Bool.not_false]
    wp_auto
    rw [Hprev]
    wp_auto
    iapply HΦ
    iright
    iframe

/-- The node `makeLinkedEntries` stores for entry `e`, with the given links. -/
def linkedNode (e : entry) (mat nxt prv : Loc) : node :=
  ⟨e.value', mat, e.id', nxt, prv⟩

def chainHead : List (Loc × entry × Loc) → Loc
  | [] => null
  | (n, _, _) :: _ => n

/-- `ns` linked in order, the first node's `prev` being `p`. -/
def linked : Loc → List (Loc × entry × Loc) → IProp GF
  | _, [] => iprop(True)
  | p, (n, e, m) :: rest =>
      iprop(n ↦ linkedNode e m (chainHead rest) p ∗ linked n rest)

/-- The location of the first return of `id` in a suffix, or null. -/
def matchOf (id : w64) : List entry → List Loc → Loc
  | [], _ => null
  | _, [] => null
  | e :: es, n :: ns => if e.kind' = true ∧ e.id' = id then n else matchOf id es ns

/-- `ns` is `es` in order. A return's match is null. A call's match is the node of the
earliest later return with the same id, or null when that return is absent. -/
def linkedOk : List entry → List (Loc × entry × Loc) → Prop
  | [], [] => True
  | e :: es, (_, e', m) :: ns =>
      e' = e ∧
      m = (if e.kind' = true then null else matchOf e.id' es (ns.map (·.1))) ∧
      linkedOk es ns
  | _, _ => False

/-- The nodes `lift` leaves in the list: everything except the call and its return.
`unlift` puts those two nodes back. -/
def kept (call ret : Loc) (ns : List (Loc × entry × Loc)) : List (Loc × entry × Loc) :=
  ns.filter fun x => x.1 ≠ call ∧ x.1 ≠ ret

/-- The node of the first return of `id` in a suffix, if there is one. -/
def firstRet (id : w64) : List entry → List (Loc × entry × Loc) → Option Loc
  | [], _ => none
  | _, [] => none
  | e :: es, (n, _, _) :: ns =>
      if e.kind' = true ∧ e.id' = id then some n else firstRet id es ns

/-- The id map holds exactly those return nodes. -/
def MapOk (suf : List entry) (ns : List (Loc × entry × Loc)) (M : GMap w64 Loc) : Prop :=
  ∀ id, M !! id = firstRet id suf ns

theorem matchOf_firstRet (id : w64) (suf : List entry) (ns : List (Loc × entry × Loc))
    (h : linkedOk suf ns) : matchOf id suf (ns.map (·.1)) = (firstRet id suf ns).getD null := by
  induction suf generalizing ns with
  | nil =>
      cases ns with
      | nil => rfl
      | cons _ _ => unfold linkedOk at h; cases h
  | cons e es ih =>
      cases ns with
      | nil => unfold linkedOk at h; cases h
      | cons hd rest =>
          obtain ⟨n, e', m⟩ := hd
          have hconj : e' = e ∧
              m = (if e.kind' = true then null else matchOf e.id' es (rest.map (·.1))) ∧
              linkedOk es rest := by
            simpa [linkedOk] using h
          rcases hconj with ⟨heq, -, hok⟩
          simp only [matchOf, firstRet, List.map_cons, heq]
          by_cases hc : e.kind' = true ∧ e.id' = id
          · simp [hc]
          · simp [hc]; exact ih rest hok

theorem MapOk_nil : MapOk [] [] (∅ : GMap w64 Loc) := by
  intro id
  show (∅ : GMap w64 Loc) !! id = firstRet id [] []
  simp [firstRet]

/-- `makeLinkedEntries` returns the first node of `es` linked in order (null when `es` is empty). -/
abbrev makeLinkedEntries.spec : Prop :=
  ∀ (hsl : GoSlice) (es : List entry) (dq : DFrac),
    {{ (hsl ↦*{dq} es : IProp GF) }}
      (App (Val (@! makeLinkedEntries)) (Val #hsl))
    {{ (root : Loc), RET #root; hsl ↦*{dq} es ∗
        ∃ ns : List (Loc × entry × Loc), linked null ns ∗
          ⌜linkedOk es ns ∧ root = chainHead ns ∧ ∀ x ∈ ns, x.1 ≠ null⌝ }}


end wp

end github_com.anishathalye.porcupine
end Perennial
