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

/-- A non-null `matchOf` is one of the suffix's node pointers. -/
theorem matchOf_mem (id : w64) (es : List entry) (ns : List Loc) :
    matchOf id es ns ≠ null → matchOf id es ns ∈ ns := by
  induction es generalizing ns with
  | nil => simp [matchOf]
  | cons e es ih =>
    cases ns with
    | nil => simp [matchOf]
    | cons n ns =>
      simp only [matchOf]
      by_cases h : e.kind' = true ∧ e.id' = id
      · simp [h]
      · simp only [h, ite_false]
        intro hne
        exact List.mem_cons_of_mem _ (ih ns hne)

/-- Read one node out of `linked` and keep the wand that puts it back. -/
theorem linked_borrow (m : Loc) :
    ∀ (p : Loc) (ns : List (Loc × entry × Loc)), m ∈ ns.map (·.1) →
      linked p ns ⊢ (∃ vm : node, m ↦ vm ∗ (m ↦ vm -∗ linked p ns) : IProp GF) := by
  intro p ns hm
  induction ns generalizing p with
  | nil => simp at hm
  | cons hd rest ih =>
    simp only [List.map_cons, List.mem_cons] at hm
    simp only [linked]
    rcases hm with rfl | hm
    · iintro ⟨Hn, Hr⟩
      iexists (linkedNode hd.2.1 hd.2.2 (chainHead rest) p)
      iframe Hn
      iintro Hn
      iframe Hn Hr
    · iintro ⟨Hn, Hr⟩
      ihave Hbor : iprop(∃ vm, m ↦ vm ∗ (m ↦ vm -∗ linked hd.1 rest)) $$ [Hr]
      · exact ih hd.1 hm
      icases Hbor with ⟨%vm, Hm, Hback⟩
      iexists vm
      iframe Hm
      iintro Hm
      ispecialize Hback $$ Hm
      iframe Hn Hback

/-- `ns` is `es` in order. A return's match is null. A call's match is the node of the
earliest later return with the same id, or null when that return is absent. -/
def linkedOk : List entry → List (Loc × entry × Loc) → Prop
  | [], [] => True
  | e :: es, (_, e', m) :: ns =>
      e' = e ∧
      m = (if e.kind' = true then null else matchOf e.id' es (ns.map (·.1))) ∧
      linkedOk es ns
  | _, _ => False

/-- The entry stored at position `p` is the `p`th entry of the history. -/
theorem linkedOk_get {es : List entry} {ns : List (Loc × entry × Loc)}
    (h : linkedOk es ns) {p : Nat} {nd : Loc × entry × Loc}
    (hp : ns[p]? = some nd) :
    ∃ e, es[p]? = some e ∧ nd.2.1 = e := by
  induction es generalizing ns p with
  | nil =>
    cases ns with
    | nil => simp at hp
    | cons _ _ => simp [linkedOk] at h
  | cons e es ih =>
    cases ns with
    | nil => simp [linkedOk] at h
    | cons nd0 ns =>
      simp only [linkedOk] at h
      obtain ⟨heq, -, hok⟩ := h
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        exact ⟨e, by simp, heq⟩
      | succ p =>
        simp only [List.getElem?_cons_succ] at hp ⊢
        exact ih hok hp

/-- A node whose match is not null is a call, and its match is a later node. -/
theorem linkedOk_call_of_match {es : List entry} {ns : List (Loc × entry × Loc)}
    (h : linkedOk es ns) {p : Nat} {nd : Loc × entry × Loc}
    (hp : ns[p]? = some nd) (hm : nd.2.2 ≠ null) :
    ∃ e suf, es[p]? = some e ∧ nd.2.1 = e ∧ e.kind' = false ∧
      nd.2.2 = matchOf e.id' (es.drop (p + 1)) ((ns.drop (p + 1)).map (·.1)) ∧
      ns.drop (p + 1) = suf := by
  induction es generalizing ns p nd with
  | nil =>
    cases ns with
    | nil => simp at hp
    | cons _ _ => simp [linkedOk] at h
  | cons e es ih =>
    cases ns with
    | nil => simp [linkedOk] at h
    | cons nd0 ns =>
      simp only [linkedOk] at h
      obtain ⟨heq, hmatch, hok⟩ := h
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        have hkind : e.kind' = false := by
          cases hk : e.kind'
          · rfl
          · have : nd0.2.2 = null := by simpa [hk] using hmatch
            exact absurd this hm
        refine ⟨e, ns, by simp, heq, hkind, ?_, by simp⟩
        simpa [hkind] using hmatch
      | succ p =>
        simp only [List.getElem?_cons_succ] at hp
        obtain ⟨e', suf, he', hnd, hk, hmm, hsuf⟩ := ih hok hp hm
        refine ⟨e', suf, by simpa using he', hnd, hk, ?_, ?_⟩
        · simpa [List.drop_succ_cons] using hmm
        · simpa [List.drop_succ_cons] using hsuf

/-- A non-null match is a later node, so the suffix after that node is nonempty. -/
theorem linkedOk_match_suffix {es : List entry} {ns : List (Loc × entry × Loc)}
    (h : linkedOk es ns) {p : Nat} {nd : Loc × entry × Loc}
    (hp : ns[p]? = some nd) (hm : nd.2.2 ≠ null) :
    ns.drop (p + 1) ≠ [] := by
  obtain ⟨e, suf, -, -, -, hmatch, hsuf⟩ := linkedOk_call_of_match h hp hm
  intro hnil
  have hsufnil : suf = [] := by rw [← hsuf]; exact hnil
  have : nd.2.2 = null := by
    rw [hmatch, hsuf, hsufnil]
    cases es.drop (p + 1) <;> simp [matchOf]
  exact hm this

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

/-- One node, `prev` null, and the empty tail (`True`). -/
theorem linked_singleton (n : Loc) (e : entry) :
    BiEntails (linked null [(n, e, null)])
      (iprop(n ↦ (⟨e.value', null, e.id', null, null⟩ : node) ∗ True) : IProp GF) := by
  unfold linked linkedNode
  simp only [chainHead]
  exact ⟨.rfl, .rfl⟩

/-- A nonempty list is its head and the tail. -/
theorem linked_cons (p n : Loc) (e : entry) (m : Loc) (rest : List (Loc × entry × Loc)) :
    BiEntails (linked p ((n, e, m) :: rest))
      (iprop(n ↦ linkedNode e m (chainHead rest) p ∗ linked n rest) : IProp GF) := by
  cases rest <;> simp [linked, chainHead]

theorem head_prev_upd (n : Loc) (e : entry) (m nxt p q : Loc) :
    BiEntails (iprop(n ↦ ({ linkedNode e m nxt p with prev' := q } : node)) : IProp GF)
      (iprop(n ↦ linkedNode e m nxt q) : IProp GF) := by
  unfold linkedNode
  exact ⟨.rfl, .rfl⟩

theorem new_node_pt (n : Loc) (e : entry) (nxt : Loc) :
    BiEntails (iprop(n ↦ (⟨e.value', null, e.id', nxt, null⟩ : node)) : IProp GF)
      (iprop(n ↦ linkedNode e null nxt null) : IProp GF) := by
  unfold linkedNode
  exact ⟨.rfl, .rfl⟩

theorem linkedOk_cons_ret {e : entry} {suf : List entry} {n : Loc}
    {ns : List (Loc × entry × Loc)} (hr : e.kind' = true) (h : linkedOk suf ns) :
    linkedOk (e :: suf) ((n, e, null) :: ns) := by
  simp [linkedOk, hr, h]

theorem MapOk_cons_ret {suf : List entry} {ns : List (Loc × entry × Loc)} {M : GMap w64 Loc}
    {e : entry} {n : Loc} (hmap : MapOk suf ns M) (hr : e.kind' = true) :
    MapOk (e :: suf) ((n, e, null) :: ns) (<[e.id' := n]> M) := by
  intro id
  by_cases hid : e.id' = id
  · simp [firstRet, hid, hr, GMap.lookup_insert_eq_iff]
  · simp [firstRet, hid, hr, GMap.lookup_insert_eq_iff, hmap id]

/-- A call does not change which return each id maps to. -/
theorem MapOk_cons_call {suf : List entry} {ns : List (Loc × entry × Loc)} {M : GMap w64 Loc}
    {e : entry} {n m : Loc} (hmap : MapOk suf ns M) (hc : ¬ e.kind' = true) :
    MapOk (e :: suf) ((n, e, m) :: ns) M := by
  intro id
  have hskip : ¬ (e.kind' = true ∧ e.id' = id) := by intro h; exact hc h.1
  simp [firstRet, hskip, hmap id]

theorem linkedOk_cons_call {e : entry} {suf : List entry} {n m : Loc}
    {ns : List (Loc × entry × Loc)} (hc : ¬ e.kind' = true)
    (hm : m = matchOf e.id' suf (ns.map (·.1))) (h : linkedOk suf ns) :
    linkedOk (e :: suf) ((n, e, m) :: ns) := by
  by_cases hk : e.kind' = true
  · exact absurd hk hc
  · simp [linkedOk, hk, hm, h]

/-- The looked-up match is the node of the earliest later return. -/
theorem call_match {id : w64} {suf : List entry} {ns : List (Loc × entry × Loc)}
    {M : GMap w64 Loc} (hmap : MapOk suf ns M) (hok : linkedOk suf ns) :
    (M !! id).getD (zero_val Loc) = matchOf id suf (ns.map (·.1)) := by
  rw [hmap id, matchOf_firstRet id suf ns hok]
  with_unfolding_all rfl

theorem linked_singleton_match (n : Loc) (e : entry) (m : Loc) :
    BiEntails (linked null [(n, e, m)])
      (iprop(n ↦ (⟨e.value', m, e.id', null, null⟩ : node) ∗ True) : IProp GF) := by
  unfold linked linkedNode
  simp only [chainHead]
  exact ⟨.rfl, .rfl⟩

theorem new_node_match (n : Loc) (e : entry) (m nxt : Loc) :
    BiEntails (iprop(n ↦ (⟨e.value', m, e.id', nxt, null⟩ : node)) : IProp GF)
      (iprop(n ↦ linkedNode e m nxt null) : IProp GF) := by
  unfold linkedNode
  exact ⟨.rfl, .rfl⟩

/-- `makeLinkedEntries` returns the first node of `es` linked in order (null when `es` is empty). -/
abbrev makeLinkedEntries.spec : Prop :=
  ∀ (hsl : GoSlice) (es : List entry) (dq : DFrac),
    {{ (hsl ↦*{dq} es : IProp GF) }}
      (App (Val (@! makeLinkedEntries)) (Val #hsl))
    {{ (root : Loc), RET #root; hsl ↦*{dq} es ∗
        ∃ ns : List (Loc × entry × Loc), linked null ns ∗
          ⌜linkedOk es ns ∧ root = chainHead ns ∧ ∀ x ∈ ns, x.1 ≠ null⌝ }}

theorem makeLinkedEntries.wp_proof : makeLinkedEntries.spec (GF := GF) (hG := hG) :=
    fun hsl es dq => by
  wp_start as Hsl
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_bind (App (Val exceptionDo) _)
  rw [exceptionDo_unseal]
  dsimp only [exceptionDoDef]
  wp_apply (wp_map_make1 (K := w64) (V := Loc) go.int (go.GoType.PointerType node.ty)) as %mref Hm
  irename «match» => Hmatch
  irename «$res0» => Hres
  ihave HI : (∃ (i : w64) (root : Loc) (M : GMap w64 Loc) (ns : List (Loc × entry × Loc)),
      "i" ∷ i_ptr ↦ i ∗
      "root" ∷ root_ptr ↦ root ∗
      "Hm" ∷ mref ↦$ M ∗
      "Hmatch" ∷ match_ptr ↦ mref ∗
      "entries" ∷ entries_ptr ↦ hsl ∗
      "Hres" ∷ «$res0_ptr» ↦ (zero_val Loc) ∗
      "Hsl" ∷ (hsl ↦*{dq} es) ∗
      "Hl" ∷ linked null ns ∗
      "%Hi" ∷ ⌜∃ k : Nat, sint.Z i = (k : Int) - 1 ∧ k ≤ es.length ∧
        linkedOk (List.drop k es) ns ∧ root = chainHead ns ∧
        (∀ x ∈ ns, x.1 ≠ null) ∧ MapOk (List.drop k es) ns M⌝ : IProp GF) $$
    [i root Hm Hmatch entries Hres Hsl]
  · iexists (hsl.len - W64 1), null, (∅ : GMap w64 Loc), ([] : List (Loc × entry × Loc))
    simp only [linked]
    iframe
    ipureintro
    have hdrop : List.drop es.length es = ([] : List entry) := by simp
    refine And.intro trivial ?_
    refine Exists.intro es.length ?_
    rw [hdrop]
    exact And.intro (by rw [Hlen.1]; word) (And.intro (Nat.le_refl _)
      (And.intro trivial (And.intro rfl (And.intro (by intro x hx; cases hx) MapOk_nil))))
  wp_for HI
  wp_if_destruct
  · obtain ⟨k, hik, hk, hok, hroot, hnn, hmap⟩ := Hi
    have hi0 : 0 ≤ sint.Z i := Hif
    have hk1 : 1 ≤ k := by omega
    have hidx : sint.nat i = k - 1 := by word
    have hlt : sint.Z i < sint.Z hsl.len := by word
    have hmem : k - 1 < es.length := by omega
    have hdrop : List.drop (k - 1) es = es[k - 1] :: List.drop k es := by
      have hsum : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      simpa [hsum] using List.drop_eq_getElem_cons (l := es) (i := k - 1) hmem
    simp only [hi0, hlt, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := entry.ty) hsl (sint.Z i) es dq (es[k - 1]'(hmem)) hi0)
        $$ [Hsl] as Hsl
    · iframe
      ipureintro
      rw [show (sint.Z i).toNat = k - 1 by word]
      exact List.getElem?_eq_getElem hmem
    wp_if_destruct
    · wp_pures
      wp_apply +noauto wp_mapInsert $$ Hm as Hm
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      cases ns
      · simp only [chainHead] at hroot
        subst hroot
        irename «$r0» => Hn
        wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$r0_ptr»
            ⟨es[k - 1].value', null, es[k - 1].id', null, null⟩ null (zero_val node)) $$ [Hn]
        · isplitl [Hn]
          · iexact Hn
          ileft
          ipureintro
          rfl
        iintro Hpost
        icases Hpost with (Hleft | Hright)
        · icases Hleft with ⟨%Hu, Hn⟩
          wp_pures
          wp_pures
          wp_load
          wp_pures
          wp_store
          rw [doExecute_unseal]
          dsimp only [doExecuteDef]
          wp_pures
          rw [forPostcondition_unseal]
          unfold forPostconditionDef
          iright
          ileft
          rw [executeVal_unseal]
          isplitl []
          · ipureintro; rfl
          wp_pures
          wp_load
          wp_pures
          wp_store
          wp_pures
          ihave %Hnew := typedPointsto_not_null _ _ _ $$ Hn
          ihave Hlnew : linked null [(«$r0_ptr», es[k - 1], null)] $$ [Hn]
          · iapply (linked_singleton «$r0_ptr» (es[k - 1])).mpr
            isplitl [Hn]
            · iexact Hn
            ipureintro
            trivial
          iframe
          iexists (i - W64 1), «$r0_ptr», (<[es[k - 1].id' := «$r0_ptr»]> M),
            [(«$r0_ptr», es[k - 1], null)]
          iframe
          ipureintro
          refine ⟨k - 1, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · word
          · omega
          · simpa [hdrop, linkedOk, Hif] using hok
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact Hnew
          · simpa [hdrop] using MapOk_cons_ret hmap Hif
        · icases Hright with ⟨Hn, Hbad⟩
          ihave %Hc := typedPointsto_not_null _ _ _ $$ Hbad
          exact absurd rfl Hc
      · next hd rest =>
        simp only [chainHead] at hroot
        subst hroot
        irename «$r0» => Hn
        ihave Hopen :
            iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) null ∗ linked hd.1 rest) $$ [Hl]
        · iapply (linked_cons null hd.1 hd.2.1 hd.2.2 rest).mp
          iexact Hl
        icases Hopen with ⟨Hhead, Hl⟩
        wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$r0_ptr»
            ⟨es[k - 1].value', null, es[k - 1].id', null, null⟩ hd.1
            (linkedNode hd.2.1 hd.2.2 (chainHead rest) null)) $$ [Hn Hhead]
        · isplitl [Hn]
          · iexact Hn
          iright
          iframe
          ipureintro
          rfl
        iintro Hpost
        icases Hpost with (Hleft | Hright)
        · icases Hleft with ⟨%Hu, _⟩
          exact absurd Hu (hnn hd (by simp))
        · icases Hright with ⟨Hn, Hhead⟩
          wp_pures
          wp_pures
          wp_load
          wp_pures
          wp_store
          rw [doExecute_unseal]
          dsimp only [doExecuteDef]
          wp_pures
          rw [forPostcondition_unseal]
          unfold forPostconditionDef
          iright
          ileft
          rw [executeVal_unseal]
          isplitl []
          · ipureintro; rfl
          wp_pures
          wp_load
          wp_pures
          wp_store
          wp_pures
          ihave %Hnew := typedPointsto_not_null _ _ _ $$ Hn
          ihave Hhead' : iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$r0_ptr») $$ [Hhead]
          · iapply (head_prev_upd hd.1 hd.2.1 hd.2.2 (chainHead rest) null «$r0_ptr»).mp
            iexact Hhead
          ihave Hn' :
              iprop(«$r0_ptr» ↦ linkedNode (es[k - 1]) null hd.1 null) $$ [Hn]
          · iapply (new_node_pt «$r0_ptr» (es[k - 1]) hd.1).mp
            iexact Hn
          ihave Htail : linked «$r0_ptr» (hd :: rest) $$ [Hhead' Hl]
          · iapply (linked_cons «$r0_ptr» hd.1 hd.2.1 hd.2.2 rest).mpr
            isplitl [Hhead']
            · iexact Hhead'
            iexact Hl
          ihave Hlnew : linked null ((«$r0_ptr», es[k - 1], null) :: hd :: rest) $$ [Hn' Htail]
          · iapply (linked_cons null «$r0_ptr» (es[k - 1]) null (hd :: rest)).mpr
            simp only [chainHead]
            isplitl [Hn']
            · iexact Hn'
            iexact Htail
          iframe
          iexists (i - W64 1), «$r0_ptr», (<[es[k - 1].id' := «$r0_ptr»]> M),
            ((«$r0_ptr», es[k - 1], null) :: hd :: rest)
          iframe
          ipureintro
          refine ⟨k - 1, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · word
          · omega
          · simpa [hdrop, linkedOk, Hif] using
              linkedOk_cons_ret (n := «$r0_ptr») Hif hok
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with hx | hx
            · subst hx
              exact Hnew
            · exact hnn x (by simp [hx])
          · simpa [hdrop] using MapOk_cons_ret hmap Hif
    · wp_bind
      wp_apply +noauto wp_map_lookup1 $$ Hm as Hm
      wp_pures
      wp_load
      wp_pures
      wp_alloc_auto
      wp_pures
      wp_alloc_auto
      wp_pures
      wp_store
      wp_pures
      wp_load
      wp_pures
      wp_load
      wp_pures
      cases ns
      · simp only [chainHead] at hroot
        subst hroot
        irename «$r0» => Hn
        wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$r0_ptr»
            ⟨es[k - 1].value', (M !! es[k - 1].id').getD (zero_val Loc), es[k - 1].id', null, null⟩
            null (zero_val node)) $$ [Hn]
        · isplitl [Hn]
          · iexact Hn
          ileft
          ipureintro
          rfl
        iintro Hpost
        icases Hpost with (Hleft | Hright)
        · icases Hleft with ⟨%Hu, Hn⟩
          wp_pures
          wp_pures
          wp_load
          wp_pures
          wp_store
          rw [doExecute_unseal]
          dsimp only [doExecuteDef]
          wp_pures
          rw [forPostcondition_unseal]
          unfold forPostconditionDef
          iright
          ileft
          rw [executeVal_unseal]
          isplitl []
          · ipureintro; rfl
          wp_pures
          wp_load
          wp_pures
          wp_store
          wp_pures
          ihave %Hnew := typedPointsto_not_null _ _ _ $$ Hn
          ihave Hlnew : linked null
              [(«$r0_ptr», es[k - 1], (M !! es[k - 1].id').getD (zero_val Loc))] $$ [Hn]
          · iapply (linked_singleton_match «$r0_ptr» (es[k - 1])
                ((M !! es[k - 1].id').getD (zero_val Loc))).mpr
            isplitl [Hn]
            · iexact Hn
            ipureintro
            trivial
          iframe
          iexists (i - W64 1), «$r0_ptr», M,
            [(«$r0_ptr», es[k - 1], (M !! es[k - 1].id').getD (zero_val Loc))]
          iframe
          ipureintro
          refine ⟨k - 1, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · word
          · omega
          · have hm := call_match (id := (es[k - 1]).id') hmap hok
            simpa [hdrop, linkedOk] using linkedOk_cons_call (n := «$r0_ptr») Hif hm hok
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact Hnew
          · simpa [hdrop] using MapOk_cons_call (n := «$r0_ptr») hmap Hif
        · icases Hright with ⟨Hn, Hbad⟩
          ihave %Hc := typedPointsto_not_null _ _ _ $$ Hbad
          exact absurd rfl Hc
      · next hd rest =>
        simp only [chainHead] at hroot
        subst hroot
        irename «$r0» => Hn
        ihave Hopen :
            iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) null ∗ linked hd.1 rest) $$ [Hl]
        · iapply (linked_cons null hd.1 hd.2.1 hd.2.2 rest).mp
          iexact Hl
        icases Hopen with ⟨Hhead, Hl⟩
        wp_apply +noauto (insertBefore.wp_proof (GF := GF) (hG := hG) «$r0_ptr»
            ⟨es[k - 1].value', (M !! es[k - 1].id').getD (zero_val Loc), es[k - 1].id', null, null⟩
            hd.1 (linkedNode hd.2.1 hd.2.2 (chainHead rest) null)) $$ [Hn Hhead]
        · isplitl [Hn]
          · iexact Hn
          iright
          iframe
          ipureintro
          rfl
        iintro Hpost
        icases Hpost with (Hleft | Hright)
        · icases Hleft with ⟨%Hu, _⟩
          exact absurd Hu (hnn hd (by simp))
        · icases Hright with ⟨Hn, Hhead⟩
          wp_pures
          wp_pures
          wp_load
          wp_pures
          wp_store
          rw [doExecute_unseal]
          dsimp only [doExecuteDef]
          wp_pures
          rw [forPostcondition_unseal]
          unfold forPostconditionDef
          iright
          ileft
          rw [executeVal_unseal]
          isplitl []
          · ipureintro; rfl
          wp_pures
          wp_load
          wp_pures
          wp_store
          wp_pures
          ihave %Hnew := typedPointsto_not_null _ _ _ $$ Hn
          ihave Hhead' : iprop(hd.1 ↦ linkedNode hd.2.1 hd.2.2 (chainHead rest) «$r0_ptr») $$ [Hhead]
          · iapply (head_prev_upd hd.1 hd.2.1 hd.2.2 (chainHead rest) null «$r0_ptr»).mp
            iexact Hhead
          ihave Hn' : iprop(«$r0_ptr» ↦ linkedNode (es[k - 1])
              ((M !! es[k - 1].id').getD (zero_val Loc)) hd.1 null) $$ [Hn]
          · iapply (new_node_match «$r0_ptr» (es[k - 1])
                ((M !! es[k - 1].id').getD (zero_val Loc)) hd.1).mp
            iexact Hn
          ihave Htail : linked «$r0_ptr» (hd :: rest) $$ [Hhead' Hl]
          · iapply (linked_cons «$r0_ptr» hd.1 hd.2.1 hd.2.2 rest).mpr
            isplitl [Hhead']
            · iexact Hhead'
            iexact Hl
          ihave Hlnew : linked null
              ((«$r0_ptr», es[k - 1], (M !! es[k - 1].id').getD (zero_val Loc)) :: hd :: rest)
              $$ [Hn' Htail]
          · iapply (linked_cons null «$r0_ptr» (es[k - 1])
                ((M !! es[k - 1].id').getD (zero_val Loc)) (hd :: rest)).mpr
            simp only [chainHead]
            isplitl [Hn']
            · iexact Hn'
            iexact Htail
          iframe
          iexists (i - W64 1), «$r0_ptr», M,
            ((«$r0_ptr», es[k - 1], (M !! es[k - 1].id').getD (zero_val Loc)) :: hd :: rest)
          iframe
          ipureintro
          refine ⟨k - 1, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · word
          · omega
          · have hm := call_match (id := (es[k - 1]).id') hmap hok
            simpa [hdrop, linkedOk] using
              linkedOk_cons_call (n := «$r0_ptr») Hif hm hok
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with hx | hx
            · subst hx
              exact Hnew
            · exact hnn x (by simp [hx])
          · simpa [hdrop] using MapOk_cons_call (n := «$r0_ptr») hmap Hif
  · have hlt : ¬ (0 ≤ sint.Z i) := Hif
    obtain ⟨k, hik, hk, hok, hroot, hnn, hmap⟩ := Hi
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [List.drop_zero] at hok hroot hnn hmap
    rw [hroot]
    rw [returnVal_unseal]
    dsimp only [returnValDef]
    wp_pures
    wp_load
    iapply HΦ
    iframe
    ipureintro
    exact ⟨hok, rfl, hnn⟩

end wp

end github_com.anishathalye.porcupine
end Perennial
