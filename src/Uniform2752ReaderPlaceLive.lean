import Uniform2752ReaderPlaceLayers

/-!
# The true chain packets of the placement, explicitly (audit 7 §2.3 piece 3)

`allSched sk` (Uniform2752ReaderPlaceLayers) takes as true packet of class `k` against a table `x`
the `k`-th chain step that `allTrees sk` asks when answered from `x`. This file characterizes
those packets.

* `operandOf q`: the node carried by a one-block chain packet (words 2 and 3, and bit 40 of
  word 0, the first bit of the high-bit mask). `operandOf_stepL`: it is the node `x` of
  `stepL l t lf c st ends x` (by `hiMaskOf_bit`).
* `stepOf q`: the step field of the class (`classifyQuery`); `stepOf_stepL` gives `st`.
* `tp_form`: every true packet is a `stepL l t lf c st ends x` with `x.toNat < 131 · 2^121`
  (the 4-layer form of `Top2752Leaves.leaves_shape` for the nodes actually hashed: chain starts are
  below `P_F` by `polyAt_lt`, later nodes come from `chainNodeOf`).
* `tp_link`: if the true packet of class `k > 0` is not a chain start (`0 < stepOf`), its operand
  is `chainNodeOf` of the table's reply at the true packet of class `k − 1`. Under the placed
  table this is the physical live operand: the reply at the previous physical packet, which
  `Sched.placed_tp` identifies with the normalized word at the previous distinguished cell.

These give `PhysLive` for any upper data whose live operand is `operandOf` and whose live label at
a physical chain packet is `chainNodeOf` of the previous physical reply (or the chain start).
-/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace Uniform2752.Reader.PlaceLive
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program
open Uniform2752.Reader.Schedule
open Uniform2752.Reader.PlaceLayers
open Alias29.Images.FieldTree (Node wireF wireFold wireCircuit packHdr0 hiMaskOf hiMaskOf_bit
  hiMaskOf_lt_pow nodesPayloadWord nodeLo0 nodeLo1 nodeHiBit chainNodeOf startOf coefsM TAG_CIRCUIT)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word mkQuery)
open Alias29.U2752.PacketClassifier (classifyQuery PacketKind classify_circuit)

/-! ### Decoding a chain packet -/

/-- The node carried by a one-block chain packet. -/
def operandOf (q : Query) : Node :=
  BitVec.ofNat 129 ((unpackWord q.2 2).toNat + 2 ^ 64 * (unpackWord q.2 3).toNat +
    2 ^ 128 * ((unpackWord q.2 0).toNat / 2 ^ 40 % 2))

/-- The step field of a chain class (zero for any other class). -/
def stepK : PacketKind → ℕ
  | .wotsChain _ _ _ _ st => st
  | _ => 0

noncomputable def stepOf (q : Query) : ℕ := stepK (classifyQuery q)

theorem node_split (x : Node) :
    BitVec.ofNat 129 ((nodeLo0 x).toNat + 2 ^ 64 * (nodeLo1 x).toNat + 2 ^ 128 * nodeHiBit x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have tb : nodeHiBit x = x.toNat / 2 ^ 128 % 2 := by
    unfold nodeHiBit
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hr : x.toNat / 2 ^ 128 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize x.toNat / 2 ^ 128 % 2 = r at hr ⊢
    interval_cases r <;> simp
  rw [tb, BitVec.toNat_ofNat]
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem hdr_bit40 (k layer i1 i2 s m : ℕ) :
    (packHdr0 TAG_CIRCUIT k layer i1 i2 s m).toNat / 2 ^ 40 % 2 = m % 2 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat]
  simp only [TAG_CIRCUIT]
  omega

theorem operandOf_circuit (k layer w1 i1 i2 s : ℕ) (x : Node) (rest : List Node) :
    operandOf (wireCircuit 1 (by decide) k layer w1 i1 i2 s (x :: rest)) = x := by
  unfold operandOf wireCircuit
  rw [query_word 1 (by decide) _ (show 2 < 8 * 1 by decide),
    query_word 1 (by decide) _ (show 3 < 8 * 1 by decide),
    query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, if_false, if_true]
  rw [hdr_bit40]
  have hb := hiMaskOf_bit (x :: rest) (i := 0) (by simp)
  simp only [pow_zero, Nat.div_one, List.getElem_cons_zero] at hb
  rw [hb]
  have e2 : nodesPayloadWord (x :: rest) (2 - 2) = nodeLo0 x := by
    simp [nodesPayloadWord]
  have e3 : nodesPayloadWord (x :: rest) (3 - 2) = nodeLo1 x := by
    simp [nodesPayloadWord]
  rw [e2, e3]
  exact node_split x

theorem operandOf_stepL (l t lf c st : ℕ) (ends : List Node) (x : Node) :
    operandOf (stepL l t lf c st ends x) = x := by
  unfold stepL
  split
  · unfold wireF; exact operandOf_circuit _ _ _ _ _ _ x []
  · unfold wireFold; exact operandOf_circuit _ _ _ _ _ _ x _

theorem classify_stepL (l t lf c st : ℕ) (ends : List Node) (x : Node) (hl : l < 4) (ht : t < treesL l)
    (hlf : lf < Alias29.Images.Tree.htN l) (hc : c < chainsL l) (hst : st + 1 < widthL l c) :
    classifyQuery (stepL l t lf c st ends x) = .wotsChain l t lf c st := by
  have hs : st < 128 := by have := widthL_le l c; omega
  have h1 : lf < 4096 := by have := htN_le l; omega
  have h2 : c < 32 := by have := chainsL_le l; omega
  have htl : t < 18446744073709551616 := by have := treesL_le l; omega
  unfold stepL
  split
  · unfold wireF
    rw [classify_circuit _ _ _ _ _ _ _ (Uniform2752.Reader.PlaceTop.mask1 x) hl h1 h2 hs (Or.inl rfl)
      (fun h => absurd h (by decide))]
    simp [htl]
  · unfold wireFold
    rw [classify_circuit _ _ _ _ _ _ _ (Uniform2752.Reader.PlaceTop.mask3 _ _ _) hl h1 h2 hs
      (Or.inl rfl) (fun h => absurd h (by decide))]
    simp [htl]

theorem stepOf_of (q : Query) {l t lf c st : ℕ} (hk : classifyQuery q = .wotsChain l t lf c st) :
    stepOf q = st := by
  unfold stepOf
  rw [hk]
  rfl

theorem stepOf_stepL (l t lf c st : ℕ) (ends : List Node) (x : Node) (hl : l < 4) (ht : t < treesL l)
    (hlf : lf < Alias29.Images.Tree.htN l) (hc : c < chainsL l) (hst : st + 1 < widthL l c) :
    stepOf (stepL l t lf c st ends x) = st :=
  stepOf_of _ (classify_stepL l t lf c st ends x hl ht hlf hc hst)

/-! ### Bounds on the hashed nodes -/

def Small (x : Node) : Prop := x.toNat < 131 * 2 ^ 121

theorem small_chainNodeOf (a : BitVec 256) : Small (chainNodeOf a) := by
  unfold Small chainNodeOf
  rw [BitVec.toNat_ofNat]
  refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 131 < 131 := Nat.mod_lt _ (by norm_num)
  generalize (a.extractLsb' 0 121).toNat = u at h1 ⊢
  generalize (a.extractLsb' 128 64).toNat % 131 = v at h2 ⊢
  have : v * 2 ^ 121 ≤ 130 * 2 ^ 121 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem small_startOf (co : List ℕ) (lf c : ℕ) : Small (startOf co lf c) := by
  unfold Small startOf
  rw [BitVec.toNat_ofNat]
  refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
  have h := Alias29.Images.FieldTree.polyAt_lt (Alias29.Images.FieldTree.L_MAX * (lf % 12) + c + 1) co
  unfold Alias29.Images.FieldTree.P_F at h
  omega

/-! ### Adjacent classified queries are linked -/

/-- Consecutive classified queries: a non-start step carries `chainNodeOf` of the reply at the
previous one. -/
def Linked (x : Query → BitVec 256) : List Query → Prop
  | [] => True
  | [_] => True
  | q :: q' :: l => (0 < stepOf q' → operandOf q' = chainNodeOf (x q)) ∧ Linked x (q' :: l)

/-- The list is empty or starts at a chain start. -/
def HeadZero : List Query → Prop
  | [] => True
  | q :: _ => stepOf q = 0

/-- Every classified query is a chain step with a small node. -/
def Elems (l : List Query) : Prop :=
  ∀ q ∈ l, ∃ (l' t lf c st : ℕ) (ends : List Node) (x : Node), q = stepL l' t lf c st ends x ∧ Small x ∧
    l' < 4 ∧ t < treesL l' ∧ lf < Alias29.Images.Tree.htN l' ∧ c < chainsL l' ∧ st + 1 < widthL l' c

theorem linked_cons (x : Query → BitVec 256) (q : Query) (l : List Query)
    (h : ∀ q', l.head? = some q' → 0 < stepOf q' → operandOf q' = chainNodeOf (x q))
    (hl : Linked x l) : Linked x (q :: l) := by
  cases l with
  | nil => trivial
  | cons q' r => exact ⟨h q' rfl, hl⟩

theorem linked_tail (x : Query → BitVec 256) (q : Query) (l : List Query) (h : Linked x (q :: l)) :
    Linked x l := by
  cases l with
  | nil => trivial
  | cons q' r => exact h.2

theorem linked_append (x : Query → BitVec 256) :
    ∀ (l₁ l₂ : List Query), Linked x l₁ → Linked x l₂ → HeadZero l₂ → Linked x (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | q :: l₁, l₂, h₁, h₂, hz => by
    rw [List.cons_append]
    refine linked_cons x q _ ?_ (linked_append x l₁ l₂ (linked_tail x q l₁ h₁) h₂ hz)
    intro q' hq' hs
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => cases hq'
      | cons r l₂ =>
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hq'
        subst hq'
        simp only [HeadZero] at hz
        omega
    | cons r l₁ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hq'
      subst hq'
      exact h₁.1 hs

theorem headZero_append (l₁ l₂ : List Query) (h₁ : HeadZero l₁) (h₂ : HeadZero l₂) :
    HeadZero (l₁ ++ l₂) := by
  cases l₁ with
  | nil => exact h₂
  | cons q l => exact h₁

/-- The program-level invariant. -/
def LP {β : Type} (p : OracleComp HashSpec β) : Prop :=
  ∀ x, Linked x (classified cls (queryList x p)) ∧ HeadZero (classified cls (queryList x p)) ∧
    Elems (classified cls (queryList x p))

theorem lp_pure {β : Type} (b : β) : LP (pure b : OracleComp HashSpec β) :=
  fun _ => ⟨trivial, trivial, fun _ h => by simp [queryList_pure, classified] at h⟩

theorem lp_bind {β γ : Type} (p : OracleComp HashSpec β) (f : β → OracleComp HashSpec γ)
    (hp : LP p) (hf : ∀ b, LP (f b)) : LP (p >>= f) := by
  intro x
  rw [queryList_bind, classified_append]
  obtain ⟨a₁, b₁, c₁⟩ := hp x
  obtain ⟨a₂, b₂, c₂⟩ := hf (evalWithAnswerFn x p) x
  refine ⟨linked_append x _ _ a₁ a₂ b₂, headZero_append _ _ b₁ b₂, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with h | h
  · exact c₁ q h
  · exact c₂ q h

/-- A program with no classified query satisfies the invariant. -/
theorem lp_of_good0 {β : Type} (c : ℕ) (p : OracleComp HashSpec β) (hp : Good cls c 0 p) : LP p := by
  intro x
  have e : classified cls (queryList x p) = [] := List.eq_nil_of_length_eq_zero (hp x).2
  rw [e]
  exact ⟨trivial, trivial, fun _ h => by cases h⟩

section
variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
include hl ht

/-- One chain from step `st`: linked, headed by step `st` with node `x0`, all small. -/
theorem chain_inv (lf c : ℕ) (ends : List Node) (hlf : lf < Alias29.Images.Tree.htN l) (hc : c < chainsL l)
    (y : Query → BitVec 256) :
    ∀ n st x0, st + n + 1 ≤ widthL l c → Small x0 →
      Linked y (classified cls (queryList y (chainL l t lf c ends st n x0))) ∧
      (∀ q, (classified cls (queryList y (chainL l t lf c ends st n x0))).head? = some q →
        stepOf q = st ∧ operandOf q = x0) ∧
      Elems (classified cls (queryList y (chainL l t lf c ends st n x0))) := by
  intro n
  induction n with
  | zero =>
    intro st x0 _ _
    refine ⟨trivial, fun q h => by simp [chainL, queryList_pure, classified] at h,
      fun _ h => by simp [chainL, queryList_pure, classified] at h⟩
  | succ n ih =>
    intro st x0 h hx0
    set q := stepL l t lf c st ends x0 with hq
    have hcls : cls q = some (idxL l t lf c st) := cls_step l t lf c st ends x0 hl ht hlf hc (by omega)
    have hlist : classified cls (queryList y (chainL l t lf c ends st (n + 1) x0)) =
        q :: classified cls (queryList y (chainL l t lf c ends (st + 1) n (chainNodeOf (y q)))) := by
      show classified cls (queryList y (Alias29.Contest.hQuery q >>= fun a => do
        let rest ← chainL l t lf c ends (st + 1) n (chainNodeOf a)
        pure (x0 :: rest))) = _
      rw [show (Alias29.Contest.hQuery q >>= fun a => do
          let rest ← chainL l t lf c ends (st + 1) n (chainNodeOf a)
          pure (x0 :: rest)) = (liftM (HashSpec.query q) >>= fun a => do
          let rest ← chainL l t lf c ends (st + 1) n (chainNodeOf a)
          pure (x0 :: rest)) from rfl, queryList_cons, classified_cons_some cls q _ _ hcls,
        queryList_bind, queryList_pure, List.append_nil]
    obtain ⟨a, b, e⟩ := ih (st + 1) (chainNodeOf (y q)) (by omega) (small_chainNodeOf _)
    rw [hlist]
    refine ⟨linked_cons y q _ (fun q' hq' _ => (b q' hq').2) a, ?_, ?_⟩
    · intro q' hq'
      simp only [List.head?_cons, Option.some.injEq] at hq'
      subst hq'
      exact ⟨stepOf_stepL l t lf c st ends x0 hl ht hlf hc (by omega), operandOf_stepL _ _ _ _ _ _ _⟩
    · intro q' hq'
      rcases List.mem_cons.mp hq' with e' | e'
      · exact ⟨l, t, lf, c, st, ends, x0, e', hx0, hl, ht, hlf, hc, by omega⟩
      · exact e q' e'

theorem lp_chainsLs (lf : ℕ) (co : List ℕ) (hlf : lf < Alias29.Images.Tree.htN l) :
    ∀ k c ends, c + k ≤ chainsL l → LP (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact lp_pure _
  | succ k ih =>
    intro c ends h
    refine lp_bind _ _ ?_ fun m => lp_bind _ _ (ih (c + 1) _ (by omega)) fun _ => lp_pure _
    intro y
    have hw := widthL_pos l c
    obtain ⟨a, b, e⟩ := chain_inv l t hl ht lf c ends hlf (by omega) y (widthL l c - 1) 0
      (startOf co lf c) (by omega) (small_startOf co lf c)
    refine ⟨a, ?_, e⟩
    cases hh : classified cls (queryList y (chainL l t lf c ends 0 (widthL l c - 1) (startOf co lf c))) with
    | nil => trivial
    | cons q r => exact (b q (by rw [hh]; rfl)).1

theorem lp_walkL (sk : SecretKey) :
    ∀ k i co, i + k ≤ Alias29.Images.Tree.htN l → LP (walkL sk l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact lp_pure _
  | succ k ih =>
    intro i co h
    refine lp_bind _ _ ?_ fun co' => lp_bind _ _ (lp_chainsLs l t hl ht i co' (by omega) _ 0 [] (by omega))
      fun _ => lp_bind _ _ (ih (i + 1) co' (by omega)) fun _ => lp_pure _
    unfold refreshL
    split
    · exact lp_of_good0 0 _ (good_coefsL 0 _ _ _ _)
    · exact lp_pure _
end

theorem lp_treeSeq (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    ∀ k t, t + k ≤ treesL l → LP (treeSeq sk l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact lp_pure _
  | succ k ih =>
    intro t h
    exact lp_bind _ _ (lp_walkL l t hl (by omega) sk _ 0 [] (by omega)) fun _ => ih (t + 1) (by omega)

theorem lp_all (sk : SecretKey) : LP (allTrees sk) := by
  unfold allTrees
  exact lp_bind _ _ (lp_treeSeq sk 3 (by decide) _ 0 (by omega)) fun _ =>
    lp_bind _ _ (lp_treeSeq sk 2 (by decide) _ 0 (by omega)) fun _ =>
      lp_bind _ _ (lp_treeSeq sk 1 (by decide) _ 0 (by omega)) fun _ =>
        lp_treeSeq sk 0 (by decide) _ 0 (by omega)

/-! ### Consequences for the true packets -/

theorem lp_linked {β : Type} {p : OracleComp HashSpec β} (h : LP p) (x : Query → BitVec 256) :
    Linked x (classified cls (queryList x p)) := (h x).1

theorem linked_get (x : Query → BitVec 256) (L : List Query) :
    ∀ (i : ℕ) (q q' : Query), Linked x L → L[i]? = some q → L[i + 1]? = some q' →
      0 < stepOf q' → operandOf q' = chainNodeOf (x q) := by
  induction L with
  | nil => intro i q q' _ h; simp at h
  | cons r L ih =>
    intro i q q' hl h h' hs
    cases L with
    | nil => simp at h'
    | cons r' L =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
        subst h h'
        exact hl.1 hs
      | succ i =>
        simp only [List.getElem?_cons_succ] at h h'
        exact ih i q q' hl.2 h h' hs

theorem link_of {β : Type} (p : OracleComp HashSpec β) (hp : LP p) (k : ℕ) (x : Query → BitVec 256)
    (q q' : Query) (h0 : (classified cls (queryList x p))[k]? = some q)
    (h1 : (classified cls (queryList x p))[k + 1]? = some q') (hs : 0 < stepOf q') :
    operandOf q' = chainNodeOf (x q) :=
  linked_get x _ k q q' (hp x).1 h0 h1 hs

theorem tp_some (sk : SecretKey) (k : ℕ) (hk : k < total) (x : Query → BitVec 256) :
    (classified cls (queryList x (allTrees sk)))[k]? = some ((allSched sk).tp k x) := by
  rw [allSched_tp]
  unfold kth
  have hlen := (good_all sk x).2
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact hk), Option.getD_some]

/-- Every true packet is a chain step `stepL l t lf c st ends x` with a small node. -/
theorem tp_form (sk : SecretKey) (k : ℕ) (hk : k < total) (x : Query → BitVec 256) :
    ∃ (l t lf c st : ℕ) (ends : List Node) (n : Node),
      (allSched sk).tp k x = stepL l t lf c st ends n ∧ Small n ∧
      l < 4 ∧ t < treesL l ∧ lf < Alias29.Images.Tree.htN l ∧ c < chainsL l ∧ st + 1 < widthL l c :=
  (lp_all sk x).2.2 _ (List.mem_of_getElem? (tp_some sk k hk x))

/-- The true packet of class `k` is the chain step whose index is `k`: the step `st` of chain `c`
of leaf `lf` of tree `t` at layer `l` with `idxL l t lf c st = k`. -/
theorem tp_index (sk : SecretKey) (k : ℕ) (hk : k < total) (x : Query → BitVec 256) :
    ∃ (l t lf c st : ℕ) (ends : List Node) (n : Node),
      (allSched sk).tp k x = stepL l t lf c st ends n ∧ idxL l t lf c st = k ∧ Small n ∧
      l < 4 ∧ t < treesL l ∧ lf < Alias29.Images.Tree.htN l ∧ c < chainsL l ∧ st + 1 < widthL l c := by
  obtain ⟨l, t, lf, c, st, ends, n, e, hs, hl, ht, hlf, hc, hst⟩ := tp_form sk k hk x
  have h1 := cls_step l t lf c st ends n hl ht hlf hc hst
  have h2 : (allSched sk).cls ((allSched sk).tp k x) = some k :=
    (allSched sk).htp k (by rw [allSched_n]; exact hk) x
  rw [allSched_cls, e, h1] at h2
  exact ⟨l, t, lf, c, st, ends, n, e, Option.some.inj h2, hs, hl, ht, hlf, hc, hst⟩

/-- A true packet that is not a chain start carries `chainNodeOf` of the reply at the previous
true packet. -/
theorem tp_link (sk : SecretKey) (k : ℕ) (hk : k + 1 < total) (x : Query → BitVec 256)
    (hs : 0 < stepOf ((allSched sk).tp (k + 1) x)) :
    operandOf ((allSched sk).tp (k + 1) x) = chainNodeOf (x ((allSched sk).tp k x)) := by
  exact link_of (allTrees sk) (lp_all sk) k x _ _ (tp_some sk k (Nat.lt_of_succ_lt hk) x)
    (tp_some sk (k + 1) hk x) hs

/-- Under the placed table the link is to the physical reply at the previous physical packet,
which is the normalized word at the previous distinguished cell. -/
theorem tp_link_placed (sk : SecretKey) (y : Query → BitVec 256) (k : ℕ) (hk : k + 1 < total)
    (hs : 0 < stepOf ((allSched sk).tp (k + 1) ((allSched sk).placeUpTo (allSched sk).n y))) :
    operandOf ((allSched sk).tp (k + 1) ((allSched sk).placeUpTo (allSched sk).n y)) =
      chainNodeOf (y ((allSched sk).d0 k)) := by
  rw [tp_link sk k hk _ hs, all_placed sk y k (Nat.lt_of_succ_lt hk)]

#print axioms tp_form
#print axioms tp_index
#print axioms tp_link
#print axioms tp_link_placed
end Uniform2752.Reader.PlaceLive
