/-
Weakest preconditions for history preprocessing.

`convertEntries` turns each event into an entry whose time is the event's index.
`fillDefault_kept` is `fillDefault` when every closure it might replace is already set.
-/
module

public import PorcupineProof.Theory.Linearizability
public import PorcupineProof.Code.github_com.anishathalye.porcupine
public import PorcupineProof.GeneratedProof.github_com.anishathalye.porcupine
public import Perennial.Proof.sort.Base
public import Perennial.Golang.Defn
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.Auto
public import Perennial.Std.ListLen

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open Lean Meta Elab Tactic

elab "alias_go_index" : tactic => do
  liftMetaTactic fun g => g.withContext do
    let mut first : Option Lean.Expr := none
    for d in ← getLCtx do
      if d.userName == `i_ptr && !d.isImplementationDetail then
        if first.isNone then
          first := some (mkFVar d.fvarId)
    match first with
    | none => throwError "no i_ptr"
    | some fv =>
      let (_, g') ← g.revert #[fv.fvarId!]
      let (_, g'') ← g'.intro `goI
      return [g'']

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def entryOfEvent [GooseExts] (i : w64) (e : Event) : entry :=
  entry.mk e.Kind' e.Value' e.Id' i e.ClientId' e.Metadata'

def converted [GooseExts] (evs : List Event) : List entry :=
  evs.zipIdx.map fun (e, i) => entryOfEvent (W64 i) e

theorem converted_snoc [GooseExts] (evs : List Event) (idx : w64) (ev : Event)
    (h0 : 0 ≤ sint.Z idx) (hlt : sint.nat idx < evs.length) (hk : evs[sint.nat idx] = ev) :
    converted (evs.take (sint.nat idx + 1)) =
      converted (evs.take (sint.nat idx)) ++ [entryOfEvent idx ev] := by
  have hwi : W64 (sint.nat idx) = idx := by word
  have htake : evs.take (sint.nat idx + 1) = evs.take (sint.nat idx) ++ [evs[sint.nat idx]] :=
    List.take_succ_eq_append_getElem hlt
  rw [converted, htake, List.zipIdx_append, List.map_append, hk]
  simp only [converted, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.zipIdx_cons,
    List.zipIdx_nil, List.map_cons, List.map_nil, entryOfEvent, Nat.zero_add, hwi]

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

abbrev convertEntries.spec : Prop :=
  ∀ (sl : GoSlice) (evs : List Event) (dq : DFrac),
    evs.length < 2 ^ 63 →
    {{ (sl ↦*{dq} evs : IProp GF) }}
      (App (Val (@! convertEntries)) (Val #sl))
    {{ (out : GoSlice), RET #out; sl ↦*{dq} evs ∗ ownSlice out (converted evs) (DFrac.own 1) }}

theorem convertEntries.wp_proof : convertEntries.spec (GF := GF) (hG := hG) :=
    fun sl evs dq hlen => by
  wp_start as Hev
  ihave %Hlen := ownSlice_len _ _ _ $$ Hev
  wp_auto
  have hnil : (zero_val GoSlice : GoSlice) = slice.nil := rfl
  rw [hnil] at *
  alias_go_index
  ihave Hnil : ((slice.nil : GoSlice) ↦* ([] : List entry) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap0 : (ownSliceCap entry slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  ihave HI : (∃ (idx j : w64) (out : GoSlice) (es : List entry) (e : Event),
      "i" ∷ i_ptr ↦ idx ∗
      "iGo" ∷ goI ↦ j ∗
      "entries" ∷ entries_ptr ↦ out ∗
      "Hes" ∷ out ↦* es ∗
      "Hcap" ∷ ownSliceCap entry out (DFrac.own 1) ∗
      "elem" ∷ elem_ptr ↦ e ∗
      "%Hi" ∷ ⌜es = converted (evs.take (sint.nat idx)) ∧ 0 ≤ sint.Z idx ∧
        sint.Z idx ≤ sint.Z sl.len⌝ : IProp GF) $$ [- HΦ Hev «$res0»]
  · iexists (W64 0), (zero_val w64), slice.nil, [], _
    iframe
    ipureintro
    refine ⟨?_, by word, by word⟩
    simp [converted, List.take_zero]
  wp_for HI
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z sl.len := ⟨Hi.2.1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem evs (sint.nat idx) as ev
    wp_apply wp_load_slice_index sl (sint.Z idx) evs dq ev Hi.2.1 $$ [Hev] as Hev
    · iframe; ipureintro; exact Hev_lookup
    simp only [callEntry, returnEntry, ReturnEvent]
    wp_store
    wp_auto
    wp_if_destruct
    · let e : entry := entry.mk true ev.Value' ev.Id' idx ev.ClientId' ev.Metadata'
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType entry.ty))))
        (Val (LiteralValueV _)))
      iapply (wp_slice_literal (V := entry) (t := entry.ty) [e] _)
      wp_pures
      isplitl []
      · ipureintro; rfl
      · iintro %one ⟨Hone, -⟩
        wp_apply (wp_slice_append (V := entry) (t := entry.ty) out es
          (slice.mk one _ _) [e] (DFrac.own 1)) $$ [Hes Hcap Hone] as %out' ⟨Hes, Hcap, -⟩
        · iframe
        wp_for_post
        iframe
        iexists idx + W64 1, idx, out', es ++ [e], _
        iframe
        ipureintro
        refine ⟨?_, by word, by word⟩
        have hltn : sint.nat idx < evs.length := by rw [Hlen.1]; word
        have hk : evs[sint.nat idx] = ev := by
          have hsome : evs[sint.nat idx]? = some (evs[sint.nat idx]) :=
            List.getElem?_eq_getElem hltn
          rw [Hev_lookup] at hsome
          exact Option.some.inj hsome.symm
        have hn : sint.nat (idx + W64 1) = sint.nat idx + 1 := by word
        rw [Hi.1, hn, converted_snoc evs idx ev Hi.2.1 hltn hk, entryOfEvent, Hif]
    · let e : entry := entry.mk false ev.Value' ev.Id' idx ev.ClientId' ev.Metadata'
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType entry.ty))))
        (Val (LiteralValueV _)))
      iapply (wp_slice_literal (V := entry) (t := entry.ty) [e] _)
      wp_pures
      isplitl []
      · ipureintro; rfl
      · iintro %one ⟨Hone, -⟩
        wp_apply (wp_slice_append (V := entry) (t := entry.ty) out es
          (slice.mk one _ _) [e] (DFrac.own 1)) $$ [Hes Hcap Hone] as %out' ⟨Hes, Hcap, -⟩
        · iframe
        wp_for_post
        iframe
        iexists idx + W64 1, idx, out', es ++ [e], _
        iframe
        ipureintro
        refine ⟨?_, by word, by word⟩
        have hltn : sint.nat idx < evs.length := by rw [Hlen.1]; word
        have hk : evs[sint.nat idx] = ev := by
          have hsome : evs[sint.nat idx]? = some (evs[sint.nat idx]) :=
            List.getElem?_eq_getElem hltn
          rw [Hev_lookup] at hsome
          exact Option.some.inj hsome.symm
        have hn : sint.nat (idx + W64 1) = sint.nat idx + 1 := by word
        have hkind : ev.Kind' = false := Bool.eq_false_of_ne_true Hif
        rw [Hi.1, hn, converted_snoc evs idx ev Hi.2.1 hltn hk, entryOfEvent, hkind]
  · have hi : sint.nat idx = evs.length := by rw [Hlen.1]; word
    rw [Hi.1, hi, List.take_length]
    iapply HΦ
    iframe

/-- The id assigned to `id`, and the map and next fresh id afterwards. -/
def renumberStep (seen : List (w64 × w64)) (next : Nat) (id : w64) :
    w64 × List (w64 × w64) × Nat :=
  match seen.find? (fun p => p.1 = id) with
  | some (_, r) => (r, seen, next)
  | none => (W64 next, (id, W64 next) :: seen, next + 1)

/-- `renumber` on a list of events, threading the id map from the left. -/
def renumberGo [GooseExts] : List Event → List (w64 × w64) → Nat → List Event
  | [], _, _ => []
  | e :: rest, seen, n =>
    let (r, seen, n) := renumberStep seen n e.Id'
    { e with Id' := r } :: renumberGo rest seen n

def renumbered [GooseExts] (evs : List Event) : List Event :=
  renumberGo evs [] 0

/-- `renumber` gives the first occurrence of each id a fresh id and reuses it later.
Other fields are unchanged. -/
abbrev renumber.spec : Prop :=
  ∀ (sl : GoSlice) (evs : List Event) (dq : DFrac),
    evs.length < 2 ^ 63 →
    {{ (sl ↦*{dq} evs : IProp GF) }}
      (App (Val (@! renumber)) (Val #sl))
    {{ (out : GoSlice), RET #out; sl ↦*{dq} evs ∗ ownSlice out (renumbered evs) (DFrac.own 1) }}

-- `renumber.wp_proof` is `renumber_wp` in `Preprocess/Renumber.lean`.

def rawPair [GooseExts] (i : Nat) (op : Operation) : List entry :=
  [entry.mk false op.Input' (W64 i) op.Call' op.ClientId' op.Metadata',
   entry.mk true op.Output' (W64 i) op.Return' op.ClientId' op.Metadata']

/-- Call then return for each operation, in order, before `sort.Sort`. -/
def rawEntries [GooseExts] (ops : List Operation) : List entry :=
  (ops.zipIdx).flatMap fun (op, i) => rawPair i op

/-- An `Operation` as a history operation. Call and return times are signed. -/
def opOf [GooseExts] (o : Operation) : Theory.Op (GoInterface × GoInterface) :=
  ⟨(o.Input', o.Output'), sint.Z o.Call', sint.Z o.Return'⟩

/-- A slice of operations as a history. -/
def histOf [GooseExts] (ops : List Operation) : List (Theory.Op (GoInterface × GoInterface)) :=
  ops.map opOf

/-- Fewer than `2^60` operations, and each call is at most its return. -/
def HistOk [GooseExts] (ops : List Operation) : Prop :=
  (ops.length : Int) < 2 ^ 60 ∧ ∀ o ∈ ops, sint.Z o.Call' ≤ sint.Z o.Return'

/-- An entry's abstract entry: its kind and its id. -/
def entryOf [GooseExts] (e : entry) : Theory.Entry :=
  ⟨e.kind', (sint.Z e.id').toNat⟩

/-- `es` are the entries of `h`: `EntriesOk`, nonnegative ids, and each entry
carries its operation's input or output and its time. -/
def EntriesFor [GooseExts] (h : List (Theory.Op (GoInterface × GoInterface))) (es : List entry) : Prop :=
  es.length = 2 * h.length ∧ Theory.EntriesOk h (es.map entryOf) ∧
    ∀ e ∈ es, 0 ≤ sint.Z e.id' ∧ ∃ o, h[(sint.Z e.id').toNat]? = some o ∧
      (if e.kind' then e.value' = o.val.2 ∧ sint.Z e.time' = o.ret
       else e.value' = o.val.1 ∧ sint.Z e.time' = o.call)

/-- `makeEntries` returns the entries of the history.

The precondition was `ops.length < 2^62` and the operation slice alone. It is
now `HistOk` (`ops.length < 2^60` and each call at most its return) and
`isPkgInit` of `sort`. Holt assumes `isPkgInit` of the porcupine package and
derives `sort` by `iPkgInit`. `isPkgInit` of porcupine does not elaborate here:
this tree has no `IsPkgInit` instance for that package, and none is added. The
hypothesis is therefore `sort`'s package init, which is what that derivation
would have produced.
The postcondition was `es.Perm (rawEntries ops)`. It is now `EntriesFor
(histOf ops) es`. `makeEntries.wp_proof` is in `Preprocess/MakeEntries.lean`. -/
abbrev makeEntries.spec : Prop :=
  ∀ (sl : GoSlice) (ops : List Operation) (dq : DFrac),
    HistOk ops →
    {{ (isPkgInit (PROP := IProp GF) pkg_id.sort ∗
        sl ↦*{dq} ops : IProp GF) }}
      (App (Val (@! makeEntries)) (Val #sl))
    {{ (out : GoSlice), RET #out;
        ∃ es, out ↦* es ∗ ⌜EntriesFor (histOf ops) es⌝ ∗ sl ↦*{dq} ops }}

/-- `fillDefault` returns `m` when none of the closures it may replace is nil. -/
abbrev fillDefault_kept.spec : Prop :=
  ∀ (m : Model),
    m.Partition' ≠ func.nil →
    m.PartitionEvent' ≠ func.nil →
    m.Equal' ≠ func.nil →
    m.DescribeOperation' ≠ func.nil →
    m.DescribeState' ≠ func.nil →
    m.DescribeOperationMetadata' ≠ func.nil →
    m.Step' ≠ func.nil →
    m.StepContext' ≠ func.nil →
    {{ (True : IProp GF) }}
      (App (Val (@! fillDefault)) (Val #m))
    {{ RET #m; True }}

theorem fillDefault_kept.wp_proof : fillDefault_kept.spec (GF := GF) (hG := hG) :=
    fun m hP hPE hE hDO hDS hDM hS hSC => by
  wp_start
  repeat
    wp_auto
    simp only [decide_eq_false hP, decide_eq_false hPE, decide_eq_false hE,
      decide_eq_false hDO, decide_eq_false hDS, decide_eq_false hDM,
      decide_eq_false hS, decide_eq_false hSC]
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_pures
  wp_pures
  wp_load
  wp_auto
  rw [returnVal_unseal]
  dsimp only [returnValDef]
  wp_pures
  wp_load
  iapply HΦ
  itrivial

end wp

end github_com.anishathalye.porcupine
end Perennial
