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
public import PorcupineProof.ListLift
public import PorcupineProof.ListWp
public import PorcupineProof.BitsetWp
public import PorcupineProof.CheckSingle.StepCtx
public import PorcupineProof.CheckSingle.CallBranch
public import PorcupineProof.CheckSingle.Epilogue
public import PorcupineProof.CheckSingle.PopNil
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

/-- `Init()` returns a value of the model's initial state. The model's Go is not verified. -/
abbrev initCall (rep : GoInterface → σ → IProp GF) (f : GoFunc) (s0 : σ) : IProp GF :=
  iprop({{ (True : IProp GF) }}
    (App (Val #f) (Val #()))
    {{ (v : GoInterface), RET #v; rep v s0 }})

instance initCall_persistent (rep : GoInterface → σ → IProp GF) (f : GoFunc) (s0 : σ) :
    Persistent (initCall rep f s0) := by
  unfold initCall
  infer_instance

/-- `ctx.Err()` returns a nil error, so this iteration is not the timeout exit.
The context's Go is not verified. -/
def errNil : GoInterface → IProp GF
  | .nil => iprop(False)
  | .ok i =>
    iprop({{ (True : IProp GF) }}
      (App (Val #(methods i.ty go!"Err" i.v)) (Val #()))
      {{ RET #(GoInterface.nil); True }})

/-- `Equal(a, b)` returns `true` only for one abstract state. Both values come back.
This is the fact `cacheContains` needs. Holt states it as `equalSpec`. -/
abbrev equalFact (rep : GoInterface → σ → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (v w : GoInterface) (s t : σ),
    {{ (rep v s ∗ rep w t : IProp GF) }}
      (App (App (Val #f) (Val #v)) (Val #w))
    {{ (b : Bool), RET #b; rep v s ∗ rep w t ∗ ⌜b = true → s = t⌝ }})

instance equalFact_persistent (rep : GoInterface → σ → IProp GF) (f : GoFunc) :
    Persistent (equalFact (GF := GF) rep f) := by
  unfold equalFact
  infer_instance

/-- `Hash(state)` returns some hash and gives the state back. This is the fact
`cacheKey` needs when `Hash` is not nil. Holt states it as `hashSpec`. -/
abbrev hashFact (rep : GoInterface → σ → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (v : GoInterface) (s : σ),
    {{ (rep v s : IProp GF) }}
      (App (Val #f) (Val #v))
    {{ (x : w64), RET #x; rep v s }})

instance hashFact_persistent (rep : GoInterface → σ → IProp GF) (f : GoFunc) :
    Persistent (hashFact (GF := GF) rep f) := by
  unfold hashFact
  infer_instance

/-- `Equal` is not nil, and `Hash` is nil or satisfies `hashCall`. Holt's `isEqHash`. -/
abbrev isEqHash (rep : GoInterface → σ → IProp GF) (m : Model) : IProp GF :=
  iprop(⌜m.Equal' ≠ func.nil⌝ ∗ equalFact rep m.Equal' ∗
    (⌜m.Hash' = func.nil⌝ ∨ hashFact rep m.Hash'))

instance isEqHash_persistent (rep : GoInterface → σ → IProp GF) (m : Model) :
    Persistent (isEqHash (GF := GF) rep m) := by
  unfold isEqHash
  infer_instance

/-- `checkSingle` returns `true` iff `h` is linearizable. The history slice is the
Go entries `historyOf` reads, and those entries are a legal history (`EntriesOk`).

The precondition was `hist ↦ goes ∗ initCall ∗ stepCtxCall ∗ errNil`. It is now
those four and `isEqHash`: `Equal` is not nil and satisfies `equalFact`, and
`Hash` is nil or satisfies `hashFact`. `cacheKey` and `cacheContains` need those
facts. Holt's `isModelFilled` is `initSpec ∗ stepCtxSpec ∗ isEqHash`; this spec
keeps `initCall` and `stepCtxCall` and adds the same `isEqHash`. The post is
unchanged. -/
abbrev checkSingle.spec : Prop :=
  ∀ {σ α : Type} (M : SeqModel σ α) (h : List (Op α))
    (rep : GoInterface → σ → IProp GF)
    (ctx : _root_.Perennial.context.Context) (model : Model)
    (hist : GoSlice) (goes : List entry) (part : Bool) (dq : DFrac),
    EntriesOk h (historyOf goes) →
    {{ (hist ↦*{dq} goes ∗ initCall rep model.Init' M.init ∗
        stepCtxCall rep M model.StepContext' ∗ errNil ctx ∗
        isEqHash rep model : IProp GF) }}
      (App (App (App (App (Val (@! checkSingle)) (Val #ctx)) (Val #model)) (Val #hist))
        (Val #part))
    {{ (b : Bool) (lin : GoSlice), RET (PairV #b #lin);
        hist ↦*{dq} goes ∗ ⌜b = true ↔ Linearizable M h⌝ }}

/-- The match-nil arm. With an empty `calls` slice, a return returns false by
`inv_fail`, including at a cursor past the first node. Remaining goal: a call
whose match is null, and the nonempty-stack pop (`bitset.clear`, `unlift`,
`entry = entry.next`). -/
noncomputable def checkSingle_pop_nil_go {α : Sort _} : α := by sorry

/-- The `if ok` arm. At a nonempty prefix, `StepContext` runs and a refusal
advances the cursor. At the first node, `linearized.set` and `cacheKey` have
run, and `cacheContains` returns false on the empty bucket. The miss branch
clones the bitset, inserts the cache entry, pushes the call, and stores the
new state. When the return is the next node, `lift_adjacent_list` runs and
`entry` becomes `headEntry.next`. The same happens when one node sits between
the call and its return. Remaining: `lift_gap`, after the suffix is split at
the return, and re-establishing the loop invariant. `HI` still names the
original list, and the framed bitset, cache, calls, and state are still the
values from loop entry. -/
noncomputable def checkSingle_call_branch_go {α : Sort _} : α := by sorry

/-- A location in a node list splits the list at the first node with that location. -/
theorem split_at_loc (m : Loc) :
    ∀ (xs : List (Loc × entry × Loc)), m ∈ xs.map (·.1) →
      ∃ pre nd suf, xs = pre ++ nd :: suf ∧ nd.1 = m := by
  intro xs hm
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with h | hm
    · exact ⟨[], x, xs, rfl, h.symm⟩
    · obtain ⟨pre, nd, suf, hxs, hnd⟩ := ih hm
      exact ⟨x :: pre, nd, suf, by simp [hxs], hnd⟩

theorem call_at_head {σ α : Type} (_M : SeqModel σ α) (e : entry) (es : List entry)
    (hcall : e.kind' = false) :
    (rem (historyOf (e :: es)) (ids ([] : List (Frame σ))))[0]? =
      some (⟨false, uint.nat e.id'⟩ : Entry) := by
  simp [ids, rem, historyOf, theoryOf, hcall]

/-- `EntriesOk` puts both the call and the return of every operation in the
history, so the entry list has at least two entries per operation. -/
def bothEvents (n : Nat) : List Entry :=
  (List.range n).flatMap fun id => [⟨false, id⟩, ⟨true, id⟩]

theorem bothEvents_length (n : Nat) : (bothEvents n).length = 2 * n := by
  simp [bothEvents, List.length_flatMap, List.length_range]
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.map_append, List.sum_append, ih]
    omega

theorem bothEvents_nodup (n : Nat) : (bothEvents n).Nodup := by
  induction n with
  | zero => simp [bothEvents]
  | succ n ih =>
    simp only [bothEvents, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    obtain ⟨id, hid, ha⟩ := ha
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> simp <;> omega

theorem entriesOk_length_ge {α : Type} {h : List (Op α)} {goes : List entry}
    (hes : EntriesOk h (historyOf goes)) :
    2 * h.length ≤ goes.length := by
  have hsub : bothEvents h.length ⊆ historyOf goes := by
    intro e he
    simp only [bothEvents, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    obtain ⟨id, hid, he⟩ := he
    have hid' : e.id < h.length := by
      rcases he with rfl | rfl <;> exact hid
    exact (hes.2.1 e).mpr hid'
  have hlen := (bothEvents_nodup h.length).length_le_of_subset hsub
  have hhist : (historyOf goes).length = goes.length := by simp [historyOf]
  rw [bothEvents_length, hhist] at hlen
  exact hlen

/-- An id below the operation count fits in the bitset of `hist.len / 2` bits,
once the history has both events of every operation. -/
theorem bitset_index_ok {α : Type} {h : List (Op α)} {goes : List entry}
    {hist : GoSlice} (hes : EntriesOk h (historyOf goes))
    (hlen : goes.length = sint.nat hist.len) (hlen0 : 0 ≤ sint.Z hist.len)
    {id : Nat} (hid : id < h.length) :
    id / 64 < bsChunks (uint.nat (BitVec.sdiv hist.len (W64 2))) := by
  have hge := entriesOk_length_ge hes
  have hdiv : h.length ≤ sint.nat (BitVec.sdiv hist.len (W64 2)) := by
    have : sint.nat hist.len / 2 = sint.nat (BitVec.sdiv hist.len (W64 2)) := by
      word
    omega
  have hnat : uint.nat (BitVec.sdiv hist.len (W64 2)) =
      sint.nat (BitVec.sdiv hist.len (W64 2)) := by
    have : 0 ≤ sint.Z (BitVec.sdiv hist.len (W64 2)) := by word
    word
  rw [← hnat] at hdiv
  exact bsChunks_gt _ _ (Nat.lt_of_lt_of_le hid hdiv)

/-- `isEqHash` gives the hash fact `cacheKey` uses. The representation here does
not depend on a depth index. -/
theorem modelHash_of_isEqHash {σ : Type} (rep : GoInterface → σ → IProp GF) (m : Model) :
    isEqHash (GF := GF) rep m ⊢ modelHash (GF := GF) (fun _ => rep) m := by
  unfold isEqHash modelHash
  iintro ⟨_, _, Hhash⟩
  icases Hhash with (Hnil | Hfact)
  · ileft
    iexact Hnil
  · iright
    unfold hashCall
    iintro %k %v %s
    iapply Hfact

/-- `isEqHash` gives the equality fact `cacheContains` uses. -/
theorem equalCall_of_isEqHash {σ : Type} (rep : GoInterface → σ → IProp GF) (m : Model) :
    isEqHash (GF := GF) rep m ⊢ equalCall (GF := GF) (fun _ => rep) m.Equal' := by
  unfold isEqHash equalCall equalFact
  iintro ⟨_, Heq, _⟩
  iintro %k %j %v %w %s %t
  iapply Heq

/-- The search. `initCall` steps `model.Init`, the sentinel is linked in front of
the entries, and a nonempty list enters the loop. `errNil` makes `ctx.Err()`
nil, so the body continues. An empty entry list returns `true` by
`checkSingle_epilogue`. The first call uses `inv_init` and
`checkSingle_call_branch` through `StepContext`, then stores `ok` and
`newState` and sees a nil `ctx.Err`. A refused step stores `entry.next` and
re-enters the loop at the next node. A refusal cannot land past the last node:
a non-null match is a later node. The remaining holes are
`checkSingle_pop_nil_go` and `checkSingle_call_branch_go`. -/
theorem checkSingle.wp_proof : checkSingle.spec (GF := GF) (hG := hG) :=
    fun M h rep ctx model hist goes _ dq hes => by
  wp_start as ⟨Hhist, #Hinit, #Hstep, Herr, #HeqHash⟩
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
  wp_apply Hinit as %sv0 Hsv0
  irename «$a0» => Hsent
  obtain ⟨hokL, hroot, hnn⟩ := Hok
  cases ns
  · simp only [chainHead] at hroot
    subst hroot
    wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$a0_ptr»
        ⟨GoInterface.nil, null, W64 (-1), null, null⟩ null (zero_val node)) $$ [Hsent]
    · isplitl [Hsent]
      · iexact Hsent
      ileft
      ipureintro
      rfl
    iintro Hpost
    icases Hpost with (Hleft | Hright)
    · icases Hleft with ⟨%_, Hsent⟩
      -- The sentinel's `next` is nil, so the search loop does not run. `n` and
      -- `calls` are empty, so the success epilogue does not run either. `inv_init`
      -- is `Inv` for that empty list, and `checkSingle_epilogue` is the post.
      have hgoes : goes = [] := linkedOk_nil hokL rfl
      rw [exceptionDo_unseal]; dsimp [exceptionDoDef]
      wp_pures
      rw [show zero_val Loc = (null : Loc) by with_unfolding_all rfl]
      wp_alloc headEntry_ptr as Hhe
      wp_pures
      wp_store
      wp_pures
      wp_for_core
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      have hne : (#false : val) ≠ #true :=
        fun hneq => absurd (GoGlobalContext.intoVal_inj_bool hneq) (by decide)
      simp only [_root_.decide_eq_false hne, Bool.false_eq_true, ite_false]
      simp only [show decide True = true by rfl, ite_true]
      wp_pures
      wp_load
      wp_pures
      wp_apply (wp_slice_make2 (V := w64) (st := go.GoType.SliceType go.int) (t := go.int) (0 : w64))
          as %seqsl ⟨Hseq, Hseqcap⟩
      · ipureintro
        word
      wp_pures
      wp_for_core
      wp_pures
      rw [show zero_val GoSlice = slice.nil from rfl]
      wp_pures
      wp_load
      wp_pures
      simp only [_root_.decide_eq_false hne, Bool.false_eq_true, ite_false]
      simp only [show decide True = true by rfl, ite_true]
      wp_pures
      have hlen0 : hist.len = 0 := by
        have h1 := Hlen.1
        simp only [hgoes, List.length_nil] at h1
        have h2 := Hlen.2
        word
      wp_pures
      rw [show zero_val w64 = (W64 0) by with_unfolding_all rfl]
      wp_alloc iFill_ptr as HiFill
      wp_pures
      wp_store
      wp_pures
      wp_for_core
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      simp only [hlen0]
      rw [show BitVec.sdiv (0 : BitVec 64) (2#64) = (0 : BitVec 64) by decide]
      simp only [show decide (sint.Z (0#64) < sint.Z (0 : BitVec 64)) = false by decide +revert]
      simp only [_root_.decide_eq_false hne, Bool.false_eq_true, ite_false]
      simp only [show decide True = true by rfl, ite_true]
      wp_pures
      wp_load
      wp_pures
      wp_store
      wp_pures
      wp_store
      wp_pures
      rw [returnVal_unseal]
      simp only [returnValDef]
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      iapply HΦ
      iframe Hhist
      ipureintro
      exact checkSingle_epilogue hes hokL rfl hnn (inv_init M h (historyOf goes))
    · icases Hright with ⟨Hsent, Hbad⟩
      ihave %Hc := typedPointsto_not_null _ _ _ $$ Hbad
      exact absurd rfl Hc
  · next hd rest =>
    simp only [chainHead] at hroot
    subst hroot
    ihave Hopen :
        iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) null ∗ linked hd.1 rest) $$ [Hl]
    · iapply (linked_cons null hd.1 hd.2.1 hd.2.2 rest).mp
      iexact Hl
    icases Hopen with ⟨Hhead, Hl⟩
    wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$a0_ptr»
        ⟨GoInterface.nil, null, W64 (-1), null, null⟩ hd.1
        (linkedNode hd.2.1 hd.2.2 (chainHead rest) null)) $$ [Hsent Hhead]
    · isplitl [Hsent]
      · iexact Hsent
      iright
      iframe
      ipureintro
      rfl
    iintro Hpost
    icases Hpost with (Hleft | Hright)
    · icases Hleft with ⟨%Hu, _⟩
      exact absurd Hu (hnn hd (by simp))
    · icases Hright with ⟨Hsent, Hhead⟩
      wp_pures
      wp_alloc_auto
      wp_pures
      wp_store
      wp_pures
      -- The cursor is an abstract position, as in Holt's `searchInv`: `entry`
      -- points at the node of position `p`, not at a head frozen by `wp_for_core`.
      have hinv : Inv M h (historyOf goes) [] M.init 0 [] :=
        inv_init M h (historyOf goes)
      ihave Hhead' :
          hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$a0_ptr» $$ [Hhead]
      · iapply (head_prev_upd hd.1 hd.2.1 hd.2.2 (chainHead rest) null «$a0_ptr»).mp
        iexact Hhead
      ihave Hchain :
          linked «$a0_ptr» (hd :: rest) $$ [Hhead' Hl]
      · iapply (linked_cons «$a0_ptr» hd.1 hd.2.1 hd.2.2 rest).mpr
        iframe Hhead' Hl
      ihave HI : (∃ (p : Nat) (cur : Loc) (nd : Loc × entry × Loc)
          (pre suf : List (Loc × entry × Loc)),
          "entry" ∷ entry_ptr ↦ cur ∗
          "Hchain" ∷ linked «$a0_ptr» (hd :: rest) ∗
          "%Hsplit" ∷ ⌜hd :: rest = pre ++ nd :: suf ∧ pre.length = p ∧ nd.1 = cur⌝ ∗
          "%Hinv" ∷ ⌜Inv M h (historyOf goes) [] M.init p []⌝ :
          IProp GF) $$ [entry Hchain]
      · iexists 0, hd.fst, hd, [], rest
        iframe
        ipureintro
        exact ⟨⟨rfl, rfl, rfl⟩, hinv⟩
      wp_for HI
      -- The body reads the cursor at `p`, for an empty or a nonempty prefix.
      ihave Hcur :=
        linked_cursor (GF := GF) «$a0_ptr» pre nd suf $$ [Hchain]
      · rw [← Hsplit.1]
        iexact Hchain
      icases Hcur with ⟨%pred, Hnode, Hsuf, Hback⟩
      have hcur : cur = nd.1 := Hsplit.2.2.symm
      rw [hcur]
      ihave %hnd := typedPointsto_not_null nd.1 _ _ $$ Hnode
      -- The loop test is `headEntry.next != nil`. The chain is nonempty, so the
      -- head is not nil. Opening that head is the remaining step of this test
      -- once the cursor is no longer the head.
      cases pre with
      | cons pre0 pre1 =>
        -- The list is unchanged on this path, so `headEntry.next` is still `hd`.
        have hhd : hd.1 ≠ null := hnn hd (by simp)
        simp only [hhd, _root_.decide_eq_false hhd]
        simp only [show decide False = false by rfl, Bool.not_false]
        simp only [show decide True = true by rfl, ite_true]
        wp_pures
        wp_load
        wp_pures
        cases ctx
        · rename_i i
          wp_pures
          iunfold errNil at Herr
          ihave #HerrKeep :
              ({{ (True : IProp GF) }}
                (App (Val #(methods i.ty go!"Err" i.v)) (Val #()))
                {{ RET #(GoInterface.nil); True }}) $$ [Herr]
          · iexact Herr
          wp_apply HerrKeep
          by_cases hmatch : nd.2.2 = null
          · simp only [hmatch]
            wp_pures
            wp_load
            wp_pures
            wp_load
            wp_pures
            wp_store
            wp_pures
            wp_store
            wp_pures
            rw [exceptionDo_unseal]
            dsimp only [exceptionDoDef]
            wp_pures
            rw [returnVal_unseal]
            simp only [returnValDef]
            wp_pures
            rw [show (glv((#go!"return", #())) : val) = returnVal #() by
              rw [returnVal_unseal]; rfl]
            iapply wp_for_post_return
            wp_pures
            rw [returnVal_unseal]
            simp only [returnValDef]
            wp_pures
            wp_load
            wp_pures
            wp_load
            wp_pures
            iapply HΦ
            iframe Hhist
            ipureintro
            have hget : (hd :: rest)[p]? = some nd := by
              rw [Hsplit.1, ← Hsplit.2.1]
              simp
            obtain ⟨e, he, hnde⟩ := linkedOk_get hokL hget
            have hret : e.kind' = true := by
              cases hkind : e.kind'
              · -- A call with a null match. Remaining: this case.
                exact checkSingle_pop_nil_go
              · rfl
            have hp : (rem (historyOf goes) ([] : List Nat))[p]? =
                some (⟨true, uint.nat e.id'⟩ : Entry) := by
              have hmap : (historyOf goes)[p]? = some (theoryOf e) := by
                simp [historyOf, he]
              have hth : theoryOf e = ⟨true, uint.nat e.id'⟩ := by
                simp [theoryOf, hret]
              have hrem : rem (historyOf goes) ([] : List Nat) = historyOf goes := by
                simp [rem]
              rw [hrem, hmap, hth]
            have hnl := inv_fail (M := M) hes Hinv hp (by simp [hret])
            constructor
            · intro hfalse
              cases hfalse
            · intro hlin
              exact absurd hlin hnl
          · simp only [hmatch, decide_eq_false hmatch, Bool.not_false, ite_true]
            wp_pures
            wp_load
            wp_pures
            wp_load
            simp only [linkedNode]
            wp_pures
            rw [show zero_val Loc = (null : Loc) by with_unfolding_all rfl]
            wp_alloc matching_ptr as Hmatching
            wp_pures
            wp_store
            wp_pures
            have hget : (hd :: rest)[p]? = some nd := by
              rw [Hsplit.1, ← Hsplit.2.1]
              simp
            obtain ⟨e, suf', he, hnde, hcall, hmatch', hsuf'⟩ :=
              linkedOk_call_of_match hokL hget hmatch
            have hsufeq : suf = suf' := by
              have hdrop : (hd :: rest).drop (p + 1) = suf := by
                rw [Hsplit.1, ← Hsplit.2.1]
                simp
              rw [← hsuf', hdrop]
            subst hsufeq
            have hdrop : (hd :: rest).drop (p + 1) = suf := by
              rw [Hsplit.1, ← Hsplit.2.1]
              simp
            rw [hdrop] at hmatch'
            have hmem : nd.2.2 ∈ suf.map (·.1) := by
              rw [hmatch']
              exact matchOf_mem e.id' _ _ (hmatch'.symm ▸ hmatch)
            ihave Hbor :=
              linked_borrow (GF := GF) nd.2.2 nd.1 suf hmem $$ Hsuf
            icases Hbor with ⟨%vm, Hm, HbackM⟩
            ihave Hlink : linkBack nd.1 nd.2.2
                (linkedNode nd.2.1 nd.2.2 (chainHead suf) pred) vm
                «$a0_ptr» (hd :: rest) $$ [Hback HbackM]
            · unfold linkBack
              iintro Hv
              iintro Hm'
              ispecialize HbackM $$ Hm'
              ihave Hv' :
                  nd.1 ↦ ({ value' := nd.2.1.value', match' := nd.2.2, id' := nd.2.1.id',
                            next' := chainHead suf, prev' := pred } : node) $$ [Hv]
              · simp only [linkedNode]
                iexact Hv
              ispecialize Hback $$ Hv' HbackM
              rw [← Hsplit.1]
              iexact Hback
            have hy : uint.nat e.id' < h.length := by
              have hein : e ∈ goes := List.mem_of_getElem? he
              have hmemE : theoryOf e ∈ historyOf goes := List.mem_map_of_mem hein
              have hth : theoryOf e = ⟨false, uint.nat e.id'⟩ := by
                simp [theoryOf, hcall]
              rw [hth] at hmemE
              exact (hes.2.1 _).mp hmemE
            have ho : h[uint.nat e.id']? = some (h[uint.nat e.id']'hy) :=
              List.getElem?_eq_getElem hy
            have hp : (rem (historyOf goes) ([] : List Nat))[p]? =
                some (⟨false, uint.nat e.id'⟩ : Entry) := by
              have hmap : (historyOf goes)[p]? = some (theoryOf e) := by
                simp [historyOf, he]
              have hth : theoryOf e = ⟨false, uint.nat e.id'⟩ := by
                simp [theoryOf, hcall]
              have hrem : rem (historyOf goes) ([] : List Nat) = historyOf goes := by
                simp [rem]
              rw [hrem, hmap, hth]
            have hval : (linkedNode nd.2.1 nd.2.2 (chainHead suf) pred).value' =
                e.value' := by simp [linkedNode, hnde]
            have hmatchv : (linkedNode nd.2.1 nd.2.2 (chainHead suf) pred).match' =
                nd.2.2 := by simp [linkedNode]
            wp_apply (checkSingle_call_branch (M := M) (h := h) (es := historyOf goes)
                (rep := rep) (model := model) (ctx := GoInterface.ok i) (st := sv0)
                (s := M.init) (a := (h[uint.nat e.id']'hy).val)
                (fs := ([] : List (Frame _))) (p := p) (y := uint.nat e.id')
                (cache := ([] : List ((Nat → Prop) × _)))
                (o := h[uint.nat e.id']'hy)
                (entry_ptr := entry_ptr) (ctx_ptr := ctx_ptr) (state_ptr := state_ptr)
                (model_ptr := model_ptr) (matching_ptr := matching_ptr)
                (entryLoc := nd.1) (matchLoc := nd.2.2)
                (ve := linkedNode nd.2.1 nd.2.2 (chainHead suf) pred) (vm := vm)
                (e := e) (prev := «$a0_ptr») (ns := hd :: rest)
                hcall hmatchv hmatch hval Hinv hp ho rfl)
              $$ [Hsv0 ctx state model entry Hnode Hmatching Hm Hlink]
            · iframe
              iexact Hstep
            iintro %ok %st' Hpost
            wp_pures
            wp_alloc newState_ptr as Hnew
            wp_pures
            rw [show (zero_val Bool) = false by with_unfolding_all rfl]
            wp_alloc ok_ptr as Hok
            wp_pures
            wp_store
            wp_pures
            wp_store
            wp_pures
            iunfold callBranchPost at Hpost
            icases Hpost with ⟨Hep, Hlinked, Hold, Hctx, Hstate, Hmodel, Hmatching, Hres⟩
            wp_load
            wp_pures
            wp_apply HerrKeep
            cases ok
            · wp_pures
              icases Hres with (⟨%Hbad, _⟩ | ⟨%Hno, %Hnone, %Hskip⟩)
              · exact absurd Hbad (by decide)
              · ihave Hcur2 :=
                  linked_cursor (GF := GF) «$a0_ptr» (pre0 :: pre1) nd suf $$ [Hlinked]
                · rw [← Hsplit.1]
                  iexact Hlinked
                icases Hcur2 with ⟨%pred2, Hnode2, Hsuf2, Hback2⟩
                wp_load
                wp_pures
                wp_load
                simp only [linkedNode]
                wp_pures
                wp_store
                wp_pures
                wp_for_post
                iframe
                unfold errNil
                isplitl [Herr]
                · iexact Herr
                cases suf with
                | nil =>
                  have hget : (hd :: rest)[p]? = some nd := by
                    rw [Hsplit.1, ← Hsplit.2.1]
                    simp
                  have hne := linkedOk_match_suffix hokL hget hmatch
                  have hdrop : (hd :: rest).drop (p + 1) = [] := by
                    rw [Hsplit.1, ← Hsplit.2.1]
                    simp
                  exact absurd hdrop hne
                | cons nd2 suf2 =>
                  ihave Hnode2' :
                      nd.1 ↦ ({ value' := nd.2.1.value', match' := nd.2.2, id' := nd.2.1.id',
                                next' := chainHead (nd2 :: suf2), prev' := pred2 } : node) $$ [Hnode2]
                  · iexact Hnode2
                  ihave Hsuf2' : linked nd.1 (nd2 :: suf2) $$ [Hsuf2]
                  · iexact Hsuf2
                  ispecialize Hback2 $$ Hnode2' Hsuf2'
                  ihave Hchain2 : linked «$a0_ptr» (hd :: rest) $$ [Hback2]
                  · rw [Hsplit.1]
                    iexact Hback2
                  iexists (p + 1), nd2.1, nd2, ((pre0 :: pre1) ++ [nd]), suf2
                  iframe
                  ipureintro
                  refine ⟨⟨?_, ?_, rfl⟩, Hskip⟩
                  · rw [Hsplit.1]
                    simp
                  · have := Hsplit.2.1
                    simp at this ⊢
                    omega
            · wp_pures
              exact checkSingle_call_branch_go
        · iunfold errNil at Herr
          iexfalso
          iexact Herr
      | nil =>
        have hndhd : nd = hd := (List.cons.inj Hsplit.1).1.symm
        have hhd : hd.1 ≠ null := by rw [← hndhd]; exact hnd
        simp only [hhd, _root_.decide_eq_false hhd]
        simp only [show decide False = false by rfl, Bool.not_false]
        simp only [show decide True = true by rfl, ite_true]
        wp_pures
        wp_load
        wp_pures
        cases ctx
        · rename_i i
          wp_pures
          iunfold errNil at Herr
          ihave #HerrKeep :
              ({{ (True : IProp GF) }}
                (App (Val #(methods i.ty go!"Err" i.v)) (Val #()))
                {{ RET #(GoInterface.nil); True }}) $$ [Herr]
          · iexact Herr
          wp_apply HerrKeep
          by_cases hmatch : nd.2.2 = null
          · simp only [hmatch]
            wp_pures
            wp_load
            wp_pures
            wp_load
            wp_pures
            wp_store
            wp_pures
            wp_store
            wp_pures
            rw [exceptionDo_unseal]
            dsimp only [exceptionDoDef]
            wp_pures
            rw [returnVal_unseal]
            simp only [returnValDef]
            wp_pures
            rw [show (glv((#go!"return", #())) : val) = returnVal #() by
              rw [returnVal_unseal]; rfl]
            iapply wp_for_post_return
            wp_pures
            rw [returnVal_unseal]
            simp only [returnValDef]
            wp_pures
            wp_load
            wp_pures
            wp_load
            wp_pures
            iapply HΦ
            iframe Hhist
            ipureintro
            have hp0 : p = 0 := Hsplit.2.1.symm
            have hndhd : nd = hd := (List.cons.inj Hsplit.1).1.symm
            rw [hndhd] at hmatch
            cases goes with
            | nil => simp only [linkedOk] at hokL
            | cons e es =>
              simp only [linkedOk] at hokL
              obtain ⟨heq, hm, _⟩ := hokL
              have hret : e.kind' = true := by
                cases hkind : e.kind'
                · -- A call with a null match has no later return. `inv_fail`
                  -- needs a return. Remaining: this call case.
                  exact checkSingle_pop_nil_go
                · rfl
              have hentry : (rem (historyOf (e :: es)) ([] : List Nat))[0]? =
                  some (⟨true, uint.nat e.id'⟩ : Entry) := by
                simp [rem, historyOf, theoryOf, hret]
              have hinv0 : Inv M h (historyOf (e :: es)) [] M.init 0 [] := by
                simpa [hp0] using hinv
              have hnl := inv_fail (M := M) hes hinv0 hentry (by simp [hret])
              constructor
              · intro hfalse
                cases hfalse
              · intro hlin
                exact absurd hlin hnl
          · simp only [hmatch, decide_eq_false hmatch, Bool.not_false, ite_true]
            wp_pures
            wp_load
            wp_pures
            wp_load
            simp only [linkedNode]
            wp_pures
            rw [show zero_val Loc = (null : Loc) by with_unfolding_all rfl]
            wp_alloc matching_ptr as Hmatching
            wp_pures
            wp_store
            wp_pures
            -- `pre = []`, so the cursor is the head and the old head facts apply.
            have hndhd : nd = hd := (List.cons.inj Hsplit.1).1.symm
            have hsuf : suf = rest := by
              have hs := Hsplit.1
              rw [hndhd] at hs
              exact (List.cons.inj hs).2.symm
            subst nd
            subst suf
            ihave Hsuf' : linked hd.1 rest $$ [Hsuf]
            · iexact Hsuf
            cases goes
            · simp only [linkedOk] at hokL
            · next e es =>
              simp only [linkedOk] at hokL
              obtain ⟨heq, hm, _⟩ := hokL
              have hcall : e.kind' = false := by
                cases hkind : e.kind'
                · rfl
                · have : hd.2.2 = null := by simpa [hkind] using hm
                  exact absurd this hmatch
              have hm' : hd.2.2 = matchOf e.id' es (rest.map (·.1)) := by
                simpa [hcall] using hm
              have hmem : hd.2.2 ∈ rest.map (·.1) := by
                rw [hm']
                exact matchOf_mem e.id' es _ (hm'.symm ▸ hmatch)
              have hbor :
                  linked hd.1 rest ⊢
                    (∃ vm : node, hd.2.2 ↦ vm ∗ (hd.2.2 ↦ vm -∗ linked hd.1 rest) : IProp GF) :=
                linked_borrow hd.2.2 hd.1 rest hmem
              ihave Hbor :
                  (∃ vm : node, hd.2.2 ↦ vm ∗ (hd.2.2 ↦ vm -∗ linked hd.1 rest) : IProp GF) $$ [Hsuf']
              · iapply hbor
                iexact Hsuf'
              icases Hbor with ⟨%vm, Hm, HbackM⟩
              ihave Hnode' :
                  hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) pred $$ [Hnode]
              · simp only [linkedNode]
                iexact Hnode
              ihave Hlink : linkBack hd.1 hd.2.2
                  (linkedNode hd.2.1 hd.2.2 (chainHead rest) pred) vm
                  «$a0_ptr» (hd :: rest) $$ [Hback HbackM]
              · unfold linkBack
                iintro Hv
                iintro Hm'
                ispecialize HbackM $$ Hm'
                ihave Hv' :
                    hd.1 ↦ ({ value' := hd.2.1.value', match' := hd.2.2, id' := hd.2.1.id',
                              next' := chainHead rest, prev' := pred } : node) $$ [Hv]
                · simp only [linkedNode]
                  iexact Hv
                ispecialize Hback $$ Hv' HbackM
                ihave Hchain' : linked «$a0_ptr» (hd :: rest) $$ [Hback]
                · simp only [List.nil_append]
                  iexact Hback
                iexact Hchain'
              have hy : uint.nat e.id' < h.length := by
                have hmemE : (⟨false, uint.nat e.id'⟩ : Entry) ∈ historyOf (e :: es) := by
                  simp [historyOf, theoryOf, hcall]
                exact (hes.2.1 _).mp hmemE
              have ho : h[uint.nat e.id']? = some (h[uint.nat e.id']'hy) :=
                List.getElem?_eq_getElem hy
              have hp : (rem (historyOf (e :: es)) (ids ([] : List (Frame _))))[0]? =
                  some (⟨false, uint.nat e.id'⟩ : Entry) :=
                call_at_head M e es hcall
              have hval : (linkedNode hd.2.1 hd.2.2 (chainHead rest) pred).value' =
                  e.value' := by simp [linkedNode, heq]
              have hmatchv : (linkedNode hd.2.1 hd.2.2 (chainHead rest) pred).match' =
                  hd.2.2 := by simp [linkedNode]
              wp_apply (checkSingle_call_branch (M := M) (h := h) (es := historyOf (e :: es))
                  (rep := rep) (model := model) (ctx := GoInterface.ok i) (st := sv0)
                  (s := M.init) (a := (h[uint.nat e.id']'hy).val)
                  (fs := ([] : List (Frame _))) (p := 0) (y := uint.nat e.id')
                  (cache := ([] : List ((Nat → Prop) × _)))
                  (o := h[uint.nat e.id']'hy)
                  (entry_ptr := entry_ptr) (ctx_ptr := ctx_ptr) (state_ptr := state_ptr)
                  (model_ptr := model_ptr) (matching_ptr := matching_ptr)
                  (entryLoc := hd.1) (matchLoc := hd.2.2)
                  (ve := linkedNode hd.2.1 hd.2.2 (chainHead rest) pred) (vm := vm)
                  (e := e) (prev := «$a0_ptr») (ns := hd :: rest)
                  hcall hmatchv hmatch hval (by
                    have hp0 : p = 0 := Hsplit.2.1.symm
                    simpa [hp0] using Hinv) hp ho rfl)
                $$ [Hsv0 ctx state model entry Hnode' Hmatching Hm Hlink]
              · iframe
                iexact Hstep
              iintro %ok %st' Hpost
              wp_pures
              wp_alloc newState_ptr as Hnew
              wp_pures
              rw [show (zero_val Bool) = false by with_unfolding_all rfl]
              wp_alloc ok_ptr as Hok
              wp_pures
              wp_store
              wp_pures
              wp_store
              wp_pures
              iunfold callBranchPost at Hpost
              icases Hpost with ⟨Hep, Hlinked, Hold, Hctx, Hstate, Hmodel, Hmatching, Hres⟩
              wp_load
              wp_pures
              wp_apply HerrKeep
              cases ok
              · wp_pures
                icases Hres with (⟨%Hbad, _⟩ | ⟨%Hno, %Hnone, %Hskip⟩)
                · exact absurd Hbad (by decide)
                · ihave Hopen :
                      iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$a0_ptr» ∗
                        linked hd.1 rest) $$ [Hlinked]
                  · rw [show (hd :: rest) = ((hd.1, hd.2.1, hd.2.2) :: rest) by rfl]
                    iapply (linked_cons «$a0_ptr» hd.1 hd.2.1 hd.2.2 rest).mp
                    iexact Hlinked
                  icases Hopen with ⟨Hnode, Htail⟩
                  wp_load
                  wp_pures
                  wp_load
                  simp only [linkedNode]
                  wp_pures
                  wp_store
                  wp_pures
                  wp_for_post
                  iframe
                  unfold errNil
                  isplitl [Herr]
                  · iexact Herr
                  cases rest with
                  | nil =>
                    exact absurd hmem (by simp)
                  | cons nd2 suf2 =>
                    ihave Hnode' :
                        hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead (nd2 :: suf2)) «$a0_ptr» $$ [Hnode]
                    · simp only [linkedNode]
                      iexact Hnode
                    ihave Hchain : linked «$a0_ptr» (hd :: nd2 :: suf2) $$ [Hnode' Htail]
                    · iapply (linked_cons «$a0_ptr» hd.1 hd.2.1 hd.2.2 (nd2 :: suf2)).mpr
                      iframe Hnode' Htail
                    iexists 1, nd2.1, nd2, [hd], suf2
                    iframe
                    ipureintro
                    exact ⟨⟨rfl, rfl, rfl⟩, Hskip⟩
              · wp_pures
                ihave Hopen :
                    iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$a0_ptr» ∗
                      linked hd.1 rest) $$ [Hlinked]
                · rw [show (hd :: rest) = ((hd.1, hd.2.1, hd.2.2) :: rest) by rfl]
                  iapply (linked_cons «$a0_ptr» hd.1 hd.2.1 hd.2.2 rest).mp
                  iexact Hlinked
                icases Hopen with ⟨Hnode, Htail⟩
                wp_load
                wp_pures
                wp_load
                wp_pures
                wp_bind (App (Val #(methods (go.GoType.PointerType bitset.ty) go!"set" #linearized_ptr))
                  (Val #hd.2.1.id'))
                rw [method_unfold (t := go.GoType.PointerType bitset.ty) (m := go!"set")]
                wp_pures
                wp_load
                wp_pures
                have hid : uint.nat hd.2.1.id' < h.length := by
                  rw [heq]
                  exact hy
                wp_apply (bitset.set.wp_proof (GF := GF) (hG := hG) lin
                  (List.replicate (bsChunks (uint.nat (BitVec.sdiv hist.len (W64 2)))) (W64 0))
                  hd.2.1.id' (by
                    simpa using bitset_index_ok hes Hlen.1 Hlen.2 hid)) $$ [Hlin]
                · iframe
                iintro Hlin
                wp_pures
                wp_load
                wp_pures
                wp_load
                wp_pures
                wp_load
                wp_pures
                icases Hres with (⟨_, Hok⟩ | ⟨%Hbad, _⟩)
                · icases Hok with ⟨%s', Hst', _⟩
                  ihave Hhash := modelHash_of_isEqHash (GF := GF) rep model $$ HeqHash
                  wp_bind (App (App (App (Val #(functions cacheKey [])) (Val #model))
                    (Val #lin)) (Val #st'))
                  wp_apply (cacheKey.wp_proof (GF := GF) (hG := hG)
                    (fun _ => rep) model lin
                    (bsSet (List.replicate (bsChunks (uint.nat (BitVec.sdiv hist.len (W64 2)))) (W64 0))
                      hd.2.1.id')
                    (DFrac.own 1) 0 st' s') $$ [Hhash Hlin Hst']
                  · iframe
                    iexact Hhash
                  iintro %key ⟨Hlin, Hst', _⟩
                  wp_auto
                  wp_apply +noauto wp_map_lookup1 $$ Hcm as Hcm
                  wp_pures
                  wp_auto
                  wp_bind (App (App (App (App (Val #(functions cacheContains [])) (Val #model))
                    (Val #(zero_val GoSlice))) (Val #lin)) (Val #st'))
                  ihave Heq := equalCall_of_isEqHash (GF := GF) rep model $$ HeqHash
                  ihave Hbk : ((slice.nil : GoSlice) ↦* ([] : List cacheEntry) : IProp GF) $$ []
                  · have hnil : (zero_val GoSlice : GoSlice) = slice.nil := rfl
                    rw [← hnil]
                    iapply ownSlice_nil
                  wp_apply (cacheContains.wp_proof (GF := GF) (hG := hG)
                    (fun _ => rep) (fun _ _ => True) model (zero_val GoSlice) []
                    (DFrac.own 1) lin
                    (bsSet (List.replicate (bsChunks (uint.nat (BitVec.sdiv hist.len (W64 2)))) (W64 0))
                      hd.2.1.id')
                    (DFrac.own 1) 0 st' s') $$ [Heq Hbk Hlin Hst']
                  · have hnil : (zero_val GoSlice : GoSlice) = slice.nil := rfl
                    rw [hnil]
                    iframe Hbk Hlin Hst'
                    isplit
                    · iexact Heq
                    · iapply BigSepL.bigSepL_nil.2
                      itrivial
                  iintro %hit ⟨Hbk, _, Hlin, Hst', _, %hfalse⟩
                  have hhit : hit = false := hfalse rfl
                  subst hhit
                  wp_pures
                  wp_auto
                  wp_bind (App (Val #(methods (go.GoType.PointerType bitset.ty) go!"clone" #linearized_ptr))
                    (Val #()))
                  rw [method_unfold (t := go.GoType.PointerType bitset.ty) (m := go!"clone")]
                  wp_pures
                  wp_load
                  wp_pures
                  wp_apply (bitset.clone.wp_proof (GF := GF) (hG := hG) lin
                    (bsSet (List.replicate (bsChunks (uint.nat (BitVec.sdiv hist.len (W64 2)))) (W64 0))
                      hd.2.1.id')
                    (DFrac.own 1)) $$ [Hlin]
                  · iframe
                  iintro %lin2 ⟨Hlin, Hlin2⟩
                  wp_pures
                  wp_auto
                  wp_apply wp_slice_literal
                  isplitr
                  · ipureintro; rfl
                  iintro %litp ⟨Hlit, HcapLit⟩
                  wp_pures
                  rw [show (zero_val GoSlice : GoSlice) = slice.nil from rfl]
                  simp only [go.arrayLiteralSize]
                  ihave Hcap0 : ownSliceCap cacheEntry (slice.nil : GoSlice) (DFrac.own 1) $$ []
                  · iapply ownSliceCap_nil
                  wp_apply (wp_slice_append (V := cacheEntry) (t := cacheEntry.ty)
                    (slice.nil : GoSlice) []
                    (slice.mk litp (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)))
                    [({ linearized' := lin2, state' := st' } : cacheEntry)]
                    (DFrac.own 1)) $$ [Hbk Hcap0 Hlit HcapLit]
                  · iframe
                  iintro %bk' ⟨Hbk', _, _⟩
                  wp_pures
                  wp_load
                  wp_pures
                  wp_load
                  wp_pures
                  wp_apply wp_mapInsert $$ Hcm as Hcm
                  wp_pures
                  wp_apply wp_slice_literal
                  isplitr
                  · ipureintro; rfl
                  iintro %callp ⟨Hcall, HcapCall⟩
                  wp_pures
                  simp only [go.arrayLiteralSize]
                  ihave Hcalls : ((slice.nil : GoSlice) ↦* ([] : List callsEntry) : IProp GF) $$ []
                  · iapply ownSlice_nil
                  ihave HcapCalls : ownSliceCap callsEntry (slice.nil : GoSlice) (DFrac.own 1) $$ []
                  · iapply ownSliceCap_nil
                  wp_apply (wp_slice_append (V := callsEntry) (t := callsEntry.ty)
                    (slice.nil : GoSlice) []
                    (slice.mk callp (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)))
                    [({ entry' := hd.1, state' := sv0 } : callsEntry)]
                    (DFrac.own 1)) $$ [Hcalls HcapCalls Hcall HcapCall]
                  · iframe
                  iintro %csl' ⟨Hcalls', _, _⟩
                  wp_pures
                  wp_store
                  wp_pures
                  wp_load
                  wp_pures
                  wp_store
                  wp_pures
                  wp_load
                  wp_pures
                  -- `lift` needs the call followed by its return. The match is
                  -- that return, so the suffix is nonempty.
                  cases rest with
                  | nil =>
                    exact absurd hmem (by simp)
                  | cons r0 rs =>
                    obtain ⟨c, ec, m⟩ := hd
                    obtain ⟨r, er, mr⟩ := r0
                    ihave HchainL :
                        linked «$a0_ptr» ((c, ec, m) :: (r, er, mr) :: rs) $$ [Hnode Htail]
                    · iapply (linked_cons «$a0_ptr» c ec m ((r, er, mr) :: rs)).mpr
                      iframe Hnode Htail
                    by_cases hadj : r = m
                    · subst hadj
                      wp_apply (lift_adjacent_list (GF := GF) (hG := hG)
                        «$a0_ptr»
                        ({ value' := GoInterface.nil, match' := null, id' := W64 (-1),
                           next' := c, prev' := null } : node)
                        c r ec er mr rs rfl) $$ [Hsent HchainL]
                      · iframe
                      iintro ⟨Hsent, Hkept, Hcall, Hret⟩
                      wp_pures
                      wp_load
                      wp_pures
                      wp_load
                      wp_pures
                      wp_store
                      -- Remaining: re-establish the loop invariant on the kept list.
                      -- `HI` still names `hd :: rest`, and the framed bitset, cache,
                      -- calls, and state are still the values from loop entry.
                      exact checkSingle_call_branch_go
                    · cases rs with
                      | nil =>
                        -- The only later node is not the match.
                        have : m ∈ [r] := by simpa using hmem
                        simp only [List.mem_singleton] at this
                        exact absurd this.symm hadj
                      | cons mid rs2 =>
                        by_cases hone : mid.1 = m
                        · rcases mid with ⟨mc, em, mm⟩
                          simp only at hone
                          subst hone
                          wp_apply (lift_one_list (GF := GF) (hG := hG)
                            «$a0_ptr»
                            ({ value' := GoInterface.nil, match' := null, id' := W64 (-1),
                               next' := c, prev' := null } : node)
                            c r mc ec er em mr mm rs2 rfl) $$ [Hsent HchainL]
                          · iframe
                          iintro ⟨Hsent, Hkept, Hcall, Hret⟩
                          wp_pures
                          wp_load
                          wp_pures
                          wp_load
                          wp_pures
                          wp_store
                          exact checkSingle_call_branch_go
                        · -- Two or more nodes sit between the call and its return.
                          have htail : m ∈ (mid :: rs2).map (·.1) := by
                            have hm' : m ∈ r :: (mid :: rs2).map (·.1) := by
                              simpa using hmem
                            rcases List.mem_cons.mp hm' with h | h
                            · exact absurd h.symm hadj
                            · exact h
                          have hrest : m ∈ rs2.map (·.1) := by
                            simp only [List.map_cons, List.mem_cons] at htail
                            rcases htail with h | h
                            · exact absurd h.symm hone
                            · exact h
                          obtain ⟨gap, ret, sufR, hrs, hret⟩ := split_at_loc m rs2 hrest
                          -- Remaining: distinct node locations, then `lift_gap`.
                          exact checkSingle_call_branch_go
                · exact absurd Hbad (by decide)
        · iunfold errNil at Herr
          iexfalso
          iexact Herr

end wp
end github_com.anishathalye.porcupine
end Perennial
