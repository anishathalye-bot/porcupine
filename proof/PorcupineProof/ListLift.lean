/-
Copyright (c) 2026 Upamanyu Sharma

Adapted from mit-pdos/etcd-grove at
`25017256b9ed3589b6a41bf50cabf9fbcd78e354`:
`Proof/github_com/anishathalye/porcupine/Nodes.lean`, `lift.lean`, and
`unlift.lean`. MIT license, as in that repository's `LICENSE`.

Holt's `nodesOwn` is every slot's node, neighbours given by a function `G`.
Here the chain is this tree's `linked` list: `nodesG` is that big separation,
and `chainG` is the function that makes it `linked`. `lift` and `unlift` update
`G` for an arbitrary call and its later return, not a fixed five- or six-node
list.
-/
module

public import PorcupineProof.Link
public import PorcupineProof.ListWp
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

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- Previous and next locations of node `i`. `i = 0` has previous `p`. -/
def chainG (p : Loc) (ns : List (Loc × entry × Loc)) : Nat → Loc × Loc
  | i =>
    (match i with
      | 0 => p
      | Nat.succ j =>
        match ns[j]? with
        | some x => x.1
        | none => p,
     match ns[i + 1]? with
     | some x => x.1
     | none => null)

/-- Node `x` with explicit neighbours, the way `linkedNode` stores them. -/
def nodeOf (x : Loc × entry × Loc) (prev next : Loc) : node :=
  linkedNode x.2.1 x.2.2 next prev

theorem linkedNode_upd (e : entry) (mat nxt prv nxt' prv' : Loc) :
    ({ linkedNode e mat nxt prv with next' := nxt', prev' := prv' } : node) =
      linkedNode e mat nxt' prv' :=
  rfl

theorem linkedNode_upd_pt (l : Loc) (e : entry) (mat nxt prv nxt' prv' : Loc) :
    (l ↦ ({ linkedNode e mat nxt prv with next' := nxt', prev' := prv' } : node) : IProp GF) ⊣⊢
      l ↦ linkedNode e mat nxt' prv' := by
  rw [linkedNode_upd]
  exact .rfl

/-- Every node of `ns`, neighbours `G i = (prev, next)`. Holt's `nodesG`. -/
def nodesG (ns : List (Loc × entry × Loc)) (G : Nat → Loc × Loc) : IProp GF :=
  [∗list] i ↦ x ∈ ns, x.1 ↦ nodeOf x (G i).1 (G i).2

/-- The chain whose neighbours are `chainG`. Holt's `nodesOwn` on this list. -/
def nodesOwn (p : Loc) (ns : List (Loc × entry × Loc)) : IProp GF :=
  nodesG ns (chainG p ns)

theorem nodesG_nil (G : Nat → Loc × Loc) :
    nodesG (GF := GF) [] G = iprop(emp) := by
  simp [nodesG]

theorem nodesOwn_nil (p : Loc) :
    nodesOwn (GF := GF) p [] = iprop(emp) := by
  simp [nodesOwn, nodesG_nil]

/-- Take node `i` out and put it back with new neighbours. -/
theorem nodesG_acc {ns : List (Loc × entry × Loc)} {i : Nat} {x : Loc × entry × Loc}
    (hx : ns[i]? = some x) (G : Nat → Loc × Loc) :
    nodesG (GF := GF) ns G ⊢
      x.1 ↦ nodeOf x (G i).1 (G i).2 ∗
      ∀ prev next,
        x.1 ↦ nodeOf x prev next -∗
        nodesG ns (fun j => if j = i then (prev, next) else G j) := by
  unfold nodesG nodeOf
  induction ns generalizing i G with
  | nil => simp at hx
  | cons a ns ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      iintro ⟨Ha, Hns⟩
      iframe Ha
      iintro %prev %next Ha
      iapply BigSepL.bigSepL_cons.mpr
      simp only [↓reduceIte]
      iframe Ha
      iapply BigSepL.bigSepL_mono (Φ := fun (k : Nat) (y : Loc × entry × Loc) =>
          y.1 ↦ linkedNode y.2.1 y.2.2 (G (k + 1)).2 (G (k + 1)).1) ?_ $$ Hns
      intro k y _
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp [hne]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx
      iintro ⟨Ha, Hns⟩
      icases ih hx (fun j => G (j + 1)) $$ Hns with ⟨Hx, Hback⟩
      iframe Hx
      iintro %prev %next Hx
      ispecialize Hback $$ %prev %next Hx
      iapply BigSepL.bigSepL_cons.mpr
      have hne0 : (0 : Nat) ≠ i + 1 := Nat.succ_ne_zero i |>.symm
      simp [hne0]
      iframe Ha
      iapply BigSepL.bigSepL_mono (Φ := fun (k : Nat) (y : Loc × entry × Loc) =>
          y.1 ↦ linkedNode y.2.1 y.2.2
            ((fun j => if j = i then (prev, next) else G (j + 1)) k).2
            ((fun j => if j = i then (prev, next) else G (j + 1)) k).1) ?_ $$ Hback
      intro k y _
      by_cases hk : k = i
      · subst hk
        simp
      · have hne : k + 1 ≠ i + 1 := fun h => hk (Nat.succ.inj h)
        simp [hk, hne]

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- `chainG` is exactly `linked`. -/
theorem nodesOwn_linked (p : Loc) (ns : List (Loc × entry × Loc)) :
    nodesOwn (GF := GF) p ns ⊣⊢ linked p ns := by
  induction ns generalizing p with
  | nil =>
    simp only [nodesOwn_nil, linked]
    exact true_emp.symm
  | cons x ns ih =>
    obtain ⟨n, e, m⟩ := x
    simp only [nodesOwn, nodesG, linked, nodeOf]
    refine BigSepL.bigSepL_cons.trans ?_
    have hprev0 : (chainG p ((n, e, m) :: ns) 0).1 = p := by simp [chainG]
    have hnext0 : (chainG p ((n, e, m) :: ns) 0).2 = chainHead ns := by
      cases ns <;> simp [chainG, chainHead]
    have htail :
        ([∗list] k ↦ y ∈ ns,
          y.fst ↦ linkedNode y.snd.fst y.snd.snd
            (chainG p ((n, e, m) :: ns) (k + 1)).2
            (chainG p ((n, e, m) :: ns) (k + 1)).1) =
          nodesG (GF := GF) ns (chainG n ns) := by
      apply BigSepL.bigSepL_eq
      intro k y hy
      have hp : (chainG p ((n, e, m) :: ns) (k + 1)).1 = (chainG n ns k).1 := by
        cases k with
        | zero => simp [chainG]
        | succ k =>
          cases hk : ns[k]? with
          | none =>
            have hnone : ns[k + 1]? = none := by
              rw [List.getElem?_eq_none_iff] at hk ⊢
              omega
            rw [hnone] at hy
            cases hy
          | some x => simp [chainG, hk]
      have hn : (chainG p ((n, e, m) :: ns) (k + 1)).2 = (chainG n ns k).2 := by
        simp [chainG, List.getElem?_cons_succ]
      simp [nodeOf, hp, hn]
    rw [hprev0, hnext0, htail]
    simp only [linkedNode]
    exact sep_congr .rfl (ih n)

/-- `lift` when the return is the call's next node and the end of the chain.
The predecessor sits outside the chain (the sentinel, or a node already split
out). Values and locations are arbitrary, apart from being distinct. -/
theorem lift_adjacent_end (pred : Loc) (vp : node) (c r : Loc) (ec er : entry) (mr : Loc)
    (hnext : vp.next' = c) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r r pred ∗ r ↦ linkedNode er mr null c : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := null } : node) ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr null pred }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hr⟩
  -- Keep the field loads in the same order as `lift_end.wp_proof`.
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  simp only [linkedNode]
  iframe

/-- `lift` when the return is the call's next node and a further node follows. -/
theorem lift_adjacent_more (pred : Loc) (vp : node) (c r s : Loc) (ec er : entry) (mr : Loc)
    (vs : node) (hs : s ≠ null) (hnext : vp.next' = c) (hsprev : vs.prev' = r) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r r pred ∗ r ↦ linkedNode er mr s c ∗ s ↦ vs : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := s } : node) ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr s pred ∗
        s ↦ ({ vs with prev' := pred } : node) }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hr, Hs⟩
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  simp only [linkedNode]
  wp_pures
  have hdec : decide (s = null) = false := _root_.decide_eq_false hs
  simp only [hdec]
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_auto
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

/-- `unlift` of the adjacent end case: the inverse of `lift_adjacent_end`. -/
theorem unlift_adjacent_end (pred : Loc) (vp : node) (c r : Loc) (ec er : entry) (mr : Loc)
    (hnext : vp.next' = null) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r r pred ∗ r ↦ linkedNode er mr null pred : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr null c }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hr⟩
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

/-- `unlift` when the return is adjacent and a further node follows. -/
theorem unlift_adjacent_more (pred : Loc) (vp : node) (c r s : Loc) (ec er : entry) (mr : Loc)
    (vs : node) (hs : s ≠ null) (hnext : vp.next' = s) (hsprev : vs.prev' = r) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r r pred ∗ r ↦ linkedNode er mr s pred ∗
        s ↦ ({ vs with prev' := pred } : node) : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr s c ∗
        s ↦ vs }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hr, Hs⟩
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  simp only [linkedNode]
  wp_pures
  have hdec : decide (s = null) = false := _root_.decide_eq_false hs
  simp only [hdec]
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_auto
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe
  have heq : vs = { vs with prev' := r } := by
    cases vs
    simpa using hsprev
  rw [heq]
  iexact Hs

/-- `lift` of a call whose return is the next node, with an arbitrary suffix.
The predecessor is owned beside the chain. -/
theorem lift_adjacent_list (pred : Loc) (vp : node) (c r : Loc) (ec er : entry) (mr : Loc)
    (suf : List (Loc × entry × Loc)) (hnext : vp.next' = c) :
    {{ (pred ↦ vp ∗ linked pred ((c, ec, r) :: (r, er, mr) :: suf) : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := chainHead suf } : node) ∗
        linked pred suf ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr (chainHead suf) pred }} := by
  iintro %Φ ⟨Hp, Hl⟩ HΦ
  simp only [chainHead]
  have hcr : chainHead ((r, er, mr) :: suf) = r := rfl
  ihave Hopen :
      iprop(c ↦ linkedNode ec r r pred ∗ linked c ((r, er, mr) :: suf)) $$ [Hl]
  · have h := linked_cons (GF := GF) pred c ec r ((r, er, mr) :: suf)
    rw [hcr] at h
    iapply h.mp
    iexact Hl
  icases Hopen with ⟨Hc, Hl⟩
  cases suf with
  | nil =>
    simp only [chainHead]
    ihave Hr : iprop(r ↦ linkedNode er mr null c ∗ linked r []) $$ [Hl]
    · have h := linked_cons (GF := GF) c r er mr []
      rw [show chainHead ([] : List (Loc × entry × Loc)) = null from rfl] at h
      iapply h.mp
      iexact Hl
    icases Hr with ⟨Hr, -⟩
    wp_apply (lift_adjacent_end pred vp c r ec er mr hnext) $$ [Hp Hc Hr]
    · iframe
    iintro ⟨Hp, Hc, Hr⟩
    iapply HΦ
    iframe Hp Hc Hr
    simp only [linked]
    itrivial
  | cons hd suf =>
    obtain ⟨s, es, ms⟩ := hd
    simp only [chainHead]
    ihave Htail :
        iprop(r ↦ linkedNode er mr s c ∗
          linked r ((s, es, ms) :: suf)) $$ [Hl]
    · have h := linked_cons (GF := GF) c r er mr ((s, es, ms) :: suf)
      rw [show chainHead ((s, es, ms) :: suf) = s from rfl] at h
      iapply h.mp
      iexact Hl
    icases Htail with ⟨Hr, Hrest⟩
    ihave Hnode :
        iprop(s ↦ linkedNode es ms (chainHead suf) r ∗ linked s suf) $$ [Hrest]
    · iapply (linked_cons r s es ms suf).mp
      iexact Hrest
    icases Hnode with ⟨Hs, Hrest⟩
    ihave %hs := typedPointsto_not_null s _ _ $$ Hs
    wp_apply (lift_adjacent_more pred vp c r s ec er mr
      (linkedNode es ms (chainHead suf) r) hs hnext rfl) $$ [Hp Hc Hr Hs]
    · iframe
    iintro ⟨Hp, Hc, Hr, Hs⟩
    iapply HΦ
    iframe Hp Hc Hr
    ihave Hs' : s ↦ linkedNode es ms (chainHead suf) pred $$ [Hs]
    · iapply (head_prev_upd (GF := GF) s es ms (chainHead suf) r pred).mp
      iexact Hs
    iapply (linked_cons pred s es ms suf).mpr
    iframe Hs' Hrest

/-- `unlift` restores the adjacent chain that `lift_adjacent_list` removed. -/
theorem unlift_adjacent_list (pred : Loc) (vp : node) (c r : Loc) (ec er : entry) (mr : Loc)
    (suf : List (Loc × entry × Loc)) (hnext : vp.next' = chainHead suf) :
    {{ (pred ↦ vp ∗ linked pred suf ∗
        c ↦ linkedNode ec r r pred ∗
        r ↦ linkedNode er mr (chainHead suf) pred : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        linked pred ((c, ec, r) :: (r, er, mr) :: suf) }} := by
  iintro %Φ ⟨Hp, Hsuf, Hc, Hr⟩ HΦ
  cases suf with
  | nil =>
    simp only [chainHead] at hnext
    wp_apply (unlift_adjacent_end pred vp c r ec er mr hnext) $$ [Hp Hc Hr]
    · iframe
    iintro ⟨Hp, Hc, Hr⟩
    iapply HΦ
    iframe Hp
    ihave Hret : iprop(r ↦ linkedNode er mr null c ∗ linked r []) $$ [Hr]
    · iframe Hr
      simp only [linked]
      itrivial
    ihave Htail : linked c [(r, er, mr)] $$ [Hret]
    · have h := linked_cons (GF := GF) c r er mr []
      rw [show chainHead ([] : List (Loc × entry × Loc)) = null from rfl] at h
      iapply h.mpr
      iexact Hret
    ihave Hchain : linked pred ((c, ec, r) :: [(r, er, mr)]) $$ [Hc Htail]
    · have h := linked_cons (GF := GF) pred c ec r [(r, er, mr)]
      rw [show chainHead [(r, er, mr)] = r from rfl] at h
      iapply h.mpr
      iframe Hc Htail
    iexact Hchain
  | cons hd suf =>
    obtain ⟨s, es, ms⟩ := hd
    simp only [chainHead] at hnext
    ihave Hnode :
        iprop(s ↦ linkedNode es ms (chainHead suf) pred ∗ linked s suf) $$ [Hsuf]
    · iapply (linked_cons (GF := GF) pred s es ms suf).mp
      iexact Hsuf
    icases Hnode with ⟨Hs, Hrest⟩
    ihave %hs := typedPointsto_not_null s _ _ $$ Hs
    ihave Hs' : s ↦ ({ linkedNode es ms (chainHead suf) r with prev' := pred } : node) $$ [Hs]
    · iapply (head_prev_upd (GF := GF) s es ms (chainHead suf) r pred).mpr
      iexact Hs
    wp_apply (unlift_adjacent_more pred vp c r s ec er mr
      (linkedNode es ms (chainHead suf) r) hs hnext rfl) $$ [Hp Hc Hr Hs']
    · iframe
    iintro ⟨Hp, Hc, Hr, Hs⟩
    iapply HΦ
    iframe Hp
    ihave Hsuf' : linked r ((s, es, ms) :: suf) $$ [Hs Hrest]
    · iapply (linked_cons (GF := GF) r s es ms suf).mpr
      iframe Hs Hrest
    ihave Htail : linked c ((r, er, mr) :: (s, es, ms) :: suf) $$ [Hr Hsuf']
    · have h := linked_cons (GF := GF) c r er mr ((s, es, ms) :: suf)
      rw [show chainHead ((s, es, ms) :: suf) = s from rfl] at h
      iapply h.mpr
      iframe Hr Hsuf'
    have h := linked_cons (GF := GF) pred c ec r ((r, er, mr) :: (s, es, ms) :: suf)
    rw [show chainHead ((r, er, mr) :: (s, es, ms) :: suf) = r from rfl] at h
    iapply h.mpr
    iframe Hc Htail

/-- `lift` when one node sits between the call and its return, and the return
is the end of the chain. -/
theorem lift_one_end (pred : Loc) (vp : node) (c m r : Loc) (ec er : entry) (mr : Loc)
    (vm : node) (hnext : vp.next' = c) (hmnext : vm.next' = r) (hmprev : vm.prev' = c) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r m pred ∗ m ↦ vm ∗
        r ↦ linkedNode er mr null m : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := m } : node) ∗
        c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := pred, next' := null } : node) ∗
        r ↦ linkedNode er mr null m }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hm, Hr⟩
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

/-- `lift` when one node sits between the call and its return, and a further
node follows the return. -/
theorem lift_one_more (pred : Loc) (vp : node) (c m r s : Loc) (ec er : entry) (mr : Loc)
    (vm vs : node) (hs : s ≠ null) (hnext : vp.next' = c)
    (hmnext : vm.next' = r) (hmprev : vm.prev' = c) (hsprev : vs.prev' = r) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r m pred ∗ m ↦ vm ∗
        r ↦ linkedNode er mr s m ∗ s ↦ vs : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := m } : node) ∗
        c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := pred, next' := s } : node) ∗
        r ↦ linkedNode er mr s m ∗
        s ↦ ({ vs with prev' := m } : node) }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hm, Hr, Hs⟩
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  simp only [linkedNode]
  wp_pures
  have hdec : decide (s = null) = false := _root_.decide_eq_false hs
  simp only [hdec]
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_auto
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

/-- `unlift` restores the one-node gap when the return is the end of the chain. -/
theorem unlift_one_end (pred : Loc) (vp : node) (c m r : Loc) (ec er : entry) (mr : Loc)
    (vm : node) (hnext : vp.next' = m) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := pred, next' := null } : node) ∗
        r ↦ linkedNode er mr null m : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := c, next' := r } : node) ∗
        r ↦ linkedNode er mr null m }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hm, Hr⟩
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe

/-- `unlift` restores the one-node gap when a further node follows the return. -/
theorem unlift_one_more (pred : Loc) (vp : node) (c m r s : Loc) (ec er : entry) (mr : Loc)
    (vm vs : node) (hs : s ≠ null) (hnext : vp.next' = m) (hsprev : vs.prev' = r) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := pred, next' := s } : node) ∗
        r ↦ linkedNode er mr s m ∗
        s ↦ ({ vs with prev' := m } : node) : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r m pred ∗
        m ↦ ({ vm with prev' := c, next' := r } : node) ∗
        r ↦ linkedNode er mr s m ∗
        s ↦ vs }} := by
  wp_start as H
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_alloc_auto
  wp_pures
  wp_load
  icases H with ⟨Hp, Hc, Hm, Hr, Hs⟩
  wp_pures
  wp_load
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  wp_pures
  wp_load
  simp only [linkedNode]
  wp_pures
  have hdec : decide (s = null) = false := _root_.decide_eq_false hs
  simp only [hdec]
  wp_pures
  wp_auto
  rw [executeVal_unseal]
  dsimp only [executeValDef]
  wp_pures
  iapply HΦ
  iframe
  have heq : vs = { vs with prev' := r } := by
    cases vs
    simpa using hsprev
  rw [heq]
  iexact Hs

/-- `lift` when the call's next and the return's previous are distinct nodes,
and the return is the end of the chain. This is `lift_end` with the call's
fields named. -/
theorem lift_sep_end (pred : Loc) (vp : node) (c nxt r mprev : Loc)
    (ec : entry) (vn vmr vmp : node)
    (hnext : vp.next' = c)
    (hcprev : (linkedNode ec r nxt pred).prev' = pred)
    (hcnxt : (linkedNode ec r nxt pred).next' = nxt)
    (hcmatch : (linkedNode ec r nxt pred).match' = r)
    (hmprev : vmr.prev' = mprev) (hmnext : vmr.next' = null)
    (h1 : c ≠ pred) (h2 : c ≠ nxt) (h3 : c ≠ r) (h4 : c ≠ mprev)
    (h5 : pred ≠ nxt) (h6 : pred ≠ r) (h7 : pred ≠ mprev)
    (h8 : nxt ≠ r) (h9 : nxt ≠ mprev) (h10 : r ≠ mprev) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r nxt pred ∗ nxt ↦ vn ∗
        r ↦ vmr ∗ mprev ↦ vmp : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := nxt } : node) ∗
        c ↦ linkedNode ec r nxt pred ∗
        nxt ↦ ({ vn with prev' := pred } : node) ∗
        r ↦ vmr ∗
        mprev ↦ ({ vmp with next' := null } : node) }} := by
  iintro %Φ ⟨Hp, Hc, Hn, Hr, Hmp⟩ HΦ
  wp_apply (lift_end.wp_proof (GF := GF) (hG := hG) c pred nxt r mprev
      (linkedNode ec r nxt pred) vp vn vmr vmp
      hcprev hcnxt hcmatch hmprev hmnext
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) $$ [Hc Hp Hn Hr Hmp]
  · iframe
  iintro ⟨Hc, Hp, Hn, Hr, Hmp⟩
  iapply HΦ
  iframe

/-- `lift` when the call's next and the return's previous are distinct, and a
node follows the return. This is `lift_mid`. -/
theorem lift_sep_more (pred : Loc) (vp : node) (c nxt r mprev s : Loc)
    (ec : entry) (vn vmr vmp vs : node) (hs : s ≠ null)
    (hcprev : (linkedNode ec r nxt pred).prev' = pred)
    (hcnxt : (linkedNode ec r nxt pred).next' = nxt)
    (hcmatch : (linkedNode ec r nxt pred).match' = r)
    (hmprev : vmr.prev' = mprev) (hmnext : vmr.next' = s)
    (h1 : c ≠ pred) (h2 : c ≠ nxt) (h3 : c ≠ r) (h4 : c ≠ mprev) (h4s : c ≠ s)
    (h5 : pred ≠ nxt) (h6 : pred ≠ r) (h7 : pred ≠ mprev) (h7s : pred ≠ s)
    (h8 : nxt ≠ r) (h9 : nxt ≠ mprev) (h9s : nxt ≠ s)
    (h10 : r ≠ mprev) (h10s : r ≠ s) (h11 : mprev ≠ s) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r nxt pred ∗ nxt ↦ vn ∗
        r ↦ vmr ∗ mprev ↦ vmp ∗ s ↦ vs : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := nxt } : node) ∗
        c ↦ linkedNode ec r nxt pred ∗
        nxt ↦ ({ vn with prev' := pred } : node) ∗
        r ↦ vmr ∗
        mprev ↦ ({ vmp with next' := s } : node) ∗
        s ↦ ({ vs with prev' := mprev } : node) }} := by
  iintro %Φ ⟨Hp, Hc, Hn, Hr, Hmp, Hs⟩ HΦ
  wp_apply (lift_mid.wp_proof (GF := GF) (hG := hG) c pred nxt r mprev s
      (linkedNode ec r nxt pred) vp vn vmr vmp vs
      hcprev hcnxt hcmatch hmprev hmnext hs
      h1 h2 h3 h4 h4s h5 h6 h7 h7s h8 h9 h9s h10 h10s h11) $$ [Hc Hp Hn Hr Hmp Hs]
  · iframe
  iintro ⟨Hc, Hp, Hn, Hr, Hmp, Hs⟩
  iapply HΦ
  iframe

/-- `unlift` when the call's next and the return's previous are distinct and
the return is the end of the chain. This is `unlift_end`. -/
theorem unlift_sep_end (pred : Loc) (vp : node) (c nxt r mprev : Loc)
    (ec : entry) (vn vmr vmp : node)
    (hcprev : (linkedNode ec r nxt pred).prev' = pred)
    (hcnxt : (linkedNode ec r nxt pred).next' = nxt)
    (hcmatch : (linkedNode ec r nxt pred).match' = r)
    (hmprev : vmr.prev' = mprev) (hmnext : vmr.next' = null)
    (h1 : c ≠ pred) (h2 : c ≠ nxt) (h3 : c ≠ r) (h4 : c ≠ mprev)
    (h5 : pred ≠ nxt) (h6 : pred ≠ r) (h7 : pred ≠ mprev)
    (h8 : nxt ≠ r) (h9 : nxt ≠ mprev) (h10 : r ≠ mprev) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r nxt pred ∗ nxt ↦ vn ∗
        r ↦ vmr ∗ mprev ↦ vmp : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r nxt pred ∗
        nxt ↦ ({ vn with prev' := c } : node) ∗
        r ↦ vmr ∗
        mprev ↦ ({ vmp with next' := r } : node) }} := by
  iintro %Φ ⟨Hp, Hc, Hn, Hr, Hmp⟩ HΦ
  wp_apply (unlift_end.wp_proof (GF := GF) (hG := hG) c pred nxt r mprev
      (linkedNode ec r nxt pred) vp vn vmr vmp
      hcprev hcnxt hcmatch hmprev hmnext
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) $$ [Hc Hp Hn Hr Hmp]
  · iframe
  iintro ⟨Hc, Hp, Hn, Hr, Hmp⟩
  iapply HΦ
  iframe

/-- `unlift` when the call's next and the return's previous are distinct and a
node follows the return. This is `unlift_mid`. -/
theorem unlift_sep_more (pred : Loc) (vp : node) (c nxt r mprev s : Loc)
    (ec : entry) (vn vmr vmp vs : node) (hs : s ≠ null)
    (hcprev : (linkedNode ec r nxt pred).prev' = pred)
    (hcnxt : (linkedNode ec r nxt pred).next' = nxt)
    (hcmatch : (linkedNode ec r nxt pred).match' = r)
    (hmprev : vmr.prev' = mprev) (hmnext : vmr.next' = s)
    (h1 : c ≠ pred) (h2 : c ≠ nxt) (h3 : c ≠ r) (h4 : c ≠ mprev) (h4s : c ≠ s)
    (h5 : pred ≠ nxt) (h6 : pred ≠ r) (h7 : pred ≠ mprev) (h7s : pred ≠ s)
    (h8 : nxt ≠ r) (h9 : nxt ≠ mprev) (h9s : nxt ≠ s)
    (h10 : r ≠ mprev) (h10s : r ≠ s) (h11 : mprev ≠ s) :
    {{ (pred ↦ vp ∗ c ↦ linkedNode ec r nxt pred ∗ nxt ↦ vn ∗
        r ↦ vmr ∗ mprev ↦ vmp ∗ s ↦ vs : IProp GF) }}
      (App (Val (@! unlift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := c } : node) ∗
        c ↦ linkedNode ec r nxt pred ∗
        nxt ↦ ({ vn with prev' := c } : node) ∗
        r ↦ vmr ∗
        mprev ↦ ({ vmp with next' := r } : node) ∗
        s ↦ ({ vs with prev' := r } : node) }} := by
  iintro %Φ ⟨Hp, Hc, Hn, Hr, Hmp, Hs⟩ HΦ
  wp_apply (unlift_mid.wp_proof (GF := GF) (hG := hG) c pred nxt r mprev s
      (linkedNode ec r nxt pred) vp vn vmr vmp vs
      hcprev hcnxt hcmatch hmprev hmnext hs
      h1 h2 h3 h4 h4s h5 h6 h7 h7s h8 h9 h9s h10 h10s h11) $$ [Hc Hp Hn Hr Hmp Hs]
  · iframe
  iintro ⟨Hc, Hp, Hn, Hr, Hmp, Hs⟩
  iapply HΦ
  iframe

/-- `lift` when exactly one node sits between the call and its return. -/
theorem lift_one_list (pred : Loc) (vp : node) (c m r : Loc) (ec em er : entry) (mm mr : Loc)
    (suf : List (Loc × entry × Loc)) (hnext : vp.next' = c) :
    {{ (pred ↦ vp ∗
        linked pred ((c, ec, r) :: (m, em, mm) :: (r, er, mr) :: suf) : IProp GF) }}
      (App (Val (@! lift)) (Val #c))
    {{ RET #();
        pred ↦ ({ vp with next' := m } : node) ∗
        linked pred ((m, em, mm) :: suf) ∗
        c ↦ linkedNode ec r m pred ∗
        r ↦ linkedNode er mr (chainHead suf) m }} := by
  iintro %Φ ⟨Hp, Hl⟩ HΦ
  have h1 := linked_cons (GF := GF) pred c ec r ((m, em, mm) :: (r, er, mr) :: suf)
  rw [show chainHead ((m, em, mm) :: (r, er, mr) :: suf) = m from rfl] at h1
  ihave Hopen :
      iprop(c ↦ linkedNode ec r m pred ∗
        linked c ((m, em, mm) :: (r, er, mr) :: suf)) $$ [Hl]
  · iapply h1.mp
    iexact Hl
  icases Hopen with ⟨Hc, Hl⟩
  have h2 := linked_cons (GF := GF) c m em mm ((r, er, mr) :: suf)
  rw [show chainHead ((r, er, mr) :: suf) = r from rfl] at h2
  ihave Hmid :
      iprop(m ↦ linkedNode em mm r c ∗ linked m ((r, er, mr) :: suf)) $$ [Hl]
  · iapply h2.mp
    iexact Hl
  icases Hmid with ⟨Hm, Hl⟩
  cases suf with
  | nil =>
    have h3 := linked_cons (GF := GF) m r er mr []
    rw [show chainHead ([] : List (Loc × entry × Loc)) = null from rfl] at h3
    ihave Hret : iprop(r ↦ linkedNode er mr null m ∗ linked r []) $$ [Hl]
    · iapply h3.mp
      iexact Hl
    icases Hret with ⟨Hr, -⟩
    wp_apply (lift_one_end pred vp c m r ec er mr (linkedNode em mm r c)
      hnext rfl rfl) $$ [Hp Hc Hm Hr]
    · iframe
    iintro ⟨Hp, Hc, Hm, Hr⟩
    iapply HΦ
    simp only [chainHead]
    iframe Hp Hc Hr
    ihave Hm' : m ↦ linkedNode em mm null pred $$ [Hm]
    · rw [linkedNode_upd]
      iexact Hm
    have hnil := linked_cons (GF := GF) pred m em mm []
    rw [show chainHead ([] : List (Loc × entry × Loc)) = null from rfl] at hnil
    iapply hnil.mpr
    iframe Hm'
    simp only [linked]
    itrivial
  | cons hd suf =>
    obtain ⟨s, es, ms⟩ := hd
    have h3 := linked_cons (GF := GF) m r er mr ((s, es, ms) :: suf)
    rw [show chainHead ((s, es, ms) :: suf) = s from rfl] at h3
    ihave Hret :
        iprop(r ↦ linkedNode er mr s m ∗ linked r ((s, es, ms) :: suf)) $$ [Hl]
    · iapply h3.mp
      iexact Hl
    icases Hret with ⟨Hr, Hrest⟩
    ihave Hnode :
        iprop(s ↦ linkedNode es ms (chainHead suf) r ∗ linked s suf) $$ [Hrest]
    · iapply (linked_cons (GF := GF) r s es ms suf).mp
      iexact Hrest
    icases Hnode with ⟨Hs, Hrest⟩
    ihave %hs := typedPointsto_not_null s _ _ $$ Hs
    wp_apply (lift_one_more pred vp c m r s ec er mr
      (linkedNode em mm r c) (linkedNode es ms (chainHead suf) r)
      hs hnext rfl rfl rfl) $$ [Hp Hc Hm Hr Hs]
    · iframe
    iintro ⟨Hp, Hc, Hm, Hr, Hs⟩
    iapply HΦ
    simp only [chainHead]
    iframe Hp Hc Hr
    ihave Hm' : m ↦ linkedNode em mm s pred $$ [Hm]
    · rw [linkedNode_upd]
      iexact Hm
    ihave Hs' : s ↦ linkedNode es ms (chainHead suf) m $$ [Hs]
    · have hset :
          (s ↦ ({ value' := (linkedNode es ms (chainHead suf) r).value',
                  match' := (linkedNode es ms (chainHead suf) r).match',
                  id' := (linkedNode es ms (chainHead suf) r).id',
                  next' := (linkedNode es ms (chainHead suf) r).next',
                  prev' := m } : node) : IProp GF) ⊢
            s ↦ linkedNode es ms (chainHead suf) m := .rfl
      iapply hset
      simp only [chainHead]
      iexact Hs
    have hcons := linked_cons (GF := GF) pred m em mm ((s, es, ms) :: suf)
    rw [show chainHead ((s, es, ms) :: suf) = s from rfl] at hcons
    iapply hcons.mpr
    iframe Hm'
    iapply (linked_cons (GF := GF) m s es ms suf).mpr
    iframe Hs' Hrest

/-- The last node of a nonempty list. -/
def lastNode (x : Loc × entry × Loc) (xs : List (Loc × entry × Loc)) : Loc × entry × Loc :=
  (x :: xs).getLast (by simp)

theorem lastNode_singleton (x : Loc × entry × Loc) : lastNode x [] = x := rfl

theorem lastNode_cons (x y : Loc × entry × Loc) (ys : List (Loc × entry × Loc)) :
    lastNode x (y :: ys) = lastNode y ys := by
  simp [lastNode, List.getLast_cons]

/-- The node before the last, or `start` when the list has one node. -/
def prevOfLast (start : Loc) (x : Loc × entry × Loc) :
    List (Loc × entry × Loc) → Loc
  | [] => start
  | y :: ys => prevOfLast x.1 y ys

/-- Split off the last node of a nonempty chain. The wand puts that node back. -/
theorem linked_last (start : Loc) (x : Loc × entry × Loc)
    (xs : List (Loc × entry × Loc)) :
    linked (GF := GF) start (x :: xs) ⊢
      (lastNode x xs).1 ↦
        linkedNode (lastNode x xs).2.1 (lastNode x xs).2.2 null (prevOfLast start x xs) ∗
      ((lastNode x xs).1 ↦
          linkedNode (lastNode x xs).2.1 (lastNode x xs).2.2 null (prevOfLast start x xs) -∗
        linked start (x :: xs)) := by
  induction xs generalizing start x with
  | nil =>
    simp only [lastNode_singleton, prevOfLast, linked, chainHead]
    iintro ⟨Hx, Hnil⟩
    iframe Hx
    iintro Hx
    iframe Hx Hnil
  | cons y ys ih =>
    simp only [lastNode_cons, prevOfLast]
    iintro H
    ihave Hopen :
        iprop(x.1 ↦ linkedNode x.2.1 x.2.2 (chainHead (y :: ys)) start ∗
          linked x.1 (y :: ys)) $$ [H]
    · have h := linked_cons (GF := GF) start x.1 x.2.1 x.2.2 (y :: ys)
      rw [show (x.1, x.2.1, x.2.2) = x from rfl] at h
      iapply h.mp
      iexact H
    icases Hopen with ⟨Hx, Hrest⟩
    ihave Hlast := ih (start := x.1) (x := y) $$ Hrest
    icases Hlast with ⟨Hlast, Hback⟩
    iframe Hlast
    iintro Hlast
    ispecialize Hback $$ Hlast
    have h := linked_cons (GF := GF) start x.1 x.2.1 x.2.2 (y :: ys)
    rw [show (x.1, x.2.1, x.2.2) = x from rfl] at h
    iapply h.mpr
    iframe Hx Hback

/-- The last node of a nonempty gap, whose `next` is the following node. -/
theorem linked_gap_last (start follow : Loc) (x : Loc × entry × Loc)
    (xs : List (Loc × entry × Loc)) (tail : List (Loc × entry × Loc))
    (hfollow : chainHead tail = follow) :
    linked (GF := GF) start (x :: xs ++ tail) ⊢
      (lastNode x xs).1 ↦
        linkedNode (lastNode x xs).2.1 (lastNode x xs).2.2 follow (prevOfLast start x xs) ∗
      ((lastNode x xs).1 ↦
          linkedNode (lastNode x xs).2.1 (lastNode x xs).2.2 follow (prevOfLast start x xs) -∗
        linked start (x :: xs ++ tail)) := by
  induction xs generalizing start x with
  | nil =>
    simp only [lastNode_singleton, prevOfLast, List.cons_append, List.nil_append]
    have h := linked_cons (GF := GF) start x.1 x.2.1 x.2.2 tail
    rw [hfollow] at h
    rw [show (x.1, x.2.1, x.2.2) = x from rfl] at h
    iintro H
    ihave Hopen := h.mp $$ H
    icases Hopen with ⟨Hx, Htail⟩
    iframe Hx
    iintro Hx
    iapply h.mpr
    iframe Hx Htail
  | cons y ys ih =>
    simp only [lastNode_cons, prevOfLast, List.cons_append]
    iintro H
    ihave Hopen :
        iprop(x.1 ↦ linkedNode x.2.1 x.2.2 (chainHead (y :: (ys ++ tail))) start ∗
          linked x.1 (y :: (ys ++ tail))) $$ [H]
    · have h := linked_cons (GF := GF) start x.1 x.2.1 x.2.2 (y :: (ys ++ tail))
      rw [show (x.1, x.2.1, x.2.2) = x from rfl] at h
      iapply h.mp
      iexact H
    icases Hopen with ⟨Hx, Hrest⟩
    ihave Hrest' : linked x.1 (y :: ys ++ tail) $$ [Hrest]
    · simp only [List.cons_append]
      iexact Hrest
    ihave Hlast := ih (start := x.1) (x := y) $$ Hrest'
    icases Hlast with ⟨Hlast, Hback⟩
    iframe Hlast
    iintro Hlast
    ispecialize Hback $$ Hlast
    have h := linked_cons (GF := GF) start x.1 x.2.1 x.2.2 (y :: (ys ++ tail))
    rw [show (x.1, x.2.1, x.2.2) = x from rfl] at h
    iapply h.mpr
    iframe Hx
    simp only [List.cons_append]
    iexact Hback

/-- The list-level gap of two or more nodes is still open. Remaining goal: from
`linked pred ((c, ec, r) :: nxt :: rest ++ (r, er, mr) :: suf)` with `rest`
nonempty, `linked_gap_last` opens the last gap node, whose `next` is the return.
The wand restores only that original node. The remaining step is to separate
the return, apply `lift_sep_end` or `lift_sep_more`, put the last gap node back
with its new `next`, and rebuild `linked pred (nxt :: rest ++ suf)`. -/
noncomputable def lift_gap {α : Sort _} : α := by sorry

/-- The list-level unlift of that gap. Remaining goal: the inverse split, then
`unlift_one_*` or `unlift_sep_*`. -/
noncomputable def unlift_gap {α : Sort _} : α := by sorry

end wp
end heap

end github_com.anishathalye.porcupine
end Perennial
