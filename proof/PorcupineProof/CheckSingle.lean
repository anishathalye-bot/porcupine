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

/-- `checkSingle` returns `true` iff `h` is linearizable. The history slice is the
Go entries `historyOf` reads, and those entries are a legal history (`EntriesOk`). -/
abbrev checkSingle.spec : Prop :=
  ∀ {σ α : Type} (M : SeqModel σ α) (h : List (Op α))
    (ctx : _root_.Perennial.context.Context) (model : Model)
    (hist : GoSlice) (goes : List entry) (part : Bool) (dq : DFrac),
    EntriesOk h (historyOf goes) →
    {{ (hist ↦*{dq} goes : IProp GF) }}
      (App (App (App (App (Val (@! checkSingle)) (Val #ctx)) (Val #model)) (Val #hist))
        (Val #part))
    {{ (b : Bool) (lin : GoSlice), RET (PairV #b #lin);
        hist ↦*{dq} goes ∗ ⌜b = true ↔ Linearizable M h⌝ }}

/-- The search. The entries are linked, the bitset is `bsChunks` zero words, the
cache map is empty, and `longest` has one nil slot per operation. The sorry is
the rest: its next redex is `model.Init`, and `Step` is the same kind of
function pointer. `lift` and `unlift` are the pointer updates a later iteration
would make. The pure exits are `checkSingle_exit_iff`. -/
theorem checkSingle.wp_proof : checkSingle.spec (GF := GF) (hG := hG) :=
    fun _ _ ctx model hist goes _ dq _ => by
  wp_start as Hhist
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
  sorry

end wp
end github_com.anishathalye.porcupine
end Perennial
