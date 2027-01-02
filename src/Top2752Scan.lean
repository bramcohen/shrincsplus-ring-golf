import Top2752Retained
import Uniform2752TopScan

/-!
# The first pass of the 2,752 HT3 heap scan

Status: proves the first-pass state machine's facts (picked values below 131 * 2^120, root agreement mod 2^19); not shown: that it matches the image or the reference tool (tied by hand only), and the recovery pass.

Statement.

* The HT3 heap is one-based: node `j < 412` joins `2j` and `2j + 1`; nodes `412 ≤ j < 824` are
  the leaves, leaf number `leafOf j` (`j - 512` for `j ≥ 512`, else `j - 100`). `shape 9 j` is
  the subtree at `j` (`shape_tips`: every tip of `shape 9 2` and `shape 9 3` is a leaf).
  Node `j` has list cap `Uniform2752.Top.cap j` (5 at a leaf) and join modulus
  `(Uniform2752.Top.row j).modulus`; two entries agree at `j` when their low 120 bits agree
  modulo it (`agree`).
* Queries: nonce `n` of leaf `j` hashes `tipQuery j n t` (kind 1, layer 3, index `leafOf j`,
  nonce in the step field, the leaf's terminal triple `t`); a join hashes
  `joinQuery j a b` (kind 2, layer 3, index `j - 2^d`, level `8 - d`, `d` the depth of `j`).
  Answers are reduced by `merkleNodeOf` (120 low bits and a digit below 131).
* The lazy pass: each node keeps its entries, oldest first; `fillP` alternates reads of the left
  and right child (`nextP`), queueing every new agreeing pair with older partners first
  (`newP`); `nextP` asks the first queued pair, while the node is below its cap. At the root
  (`firstPass`) the first queued pair is selected: `Outcome.picked a b` if no list holds a
  repeated value (`St.twins`), otherwise `Outcome.retry` with the state for the recovery pass;
  `Outcome.retry` too when no pair was found.
* `firstPass_picked`: a picked pair has both values below `131 * 2^120` and their low 120 bits
  agree modulo `2^19` (the root modulus).
* `scan : Scan` is the first pass in the interface of `Top2752Retained` (`run` is `some` only on
  `Outcome.picked`), so `cached scan sk` is the retained top of the first pass only.

What is tied to the image, by hand and not by a machine proof: the heap, caps, moduli, headers
and the lazy order are those of `tools/check_keygen_image_2752.py` (`scan`), of
docs/HypertreeImage2752.md and of the 2,755 model `Alias29SrSpec.searchP`, which this twins with
heap indices, moduli instead of bit masks and three-node leaf calls. The recovery pass is not
here.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (hQuery)
open Alias29.Images.FieldTree (Node wireCircuit merkleNodeOf InMerkle inMerkle_merkleNodeOf)
set_option autoImplicit false

/-! ### The heap -/

def leafOf (j : Nat) : Nat := if j < 512 then j - 100 else j - 512
def modulus (j : Nat) : Nat := (Uniform2752.Top.row j).modulus
def capAt (j : Nat) : Nat := Uniform2752.Top.cap j

inductive Shape
  | tip (j : Nat)
  | join (j : Nat) (l r : Shape)
  deriving DecidableEq

def shape : Nat → Nat → Shape
  | 0, j => .tip j
  | f + 1, j => if j < 412 then .join j (shape f (2 * j)) (shape f (2 * j + 1)) else .tip j

def Shape.tips : Shape → List Nat
  | .tip j => [j]
  | .join _ l r => l.tips ++ r.tips

def Shape.cap : Shape → Nat
  | .tip _ => 5
  | .join j _ _ => capAt j

theorem shape_tips : ∀ j ∈ (shape 9 2).tips ++ (shape 9 3).tips, 412 ≤ j ∧ j < 824 := by
  decide +kernel

theorem shape_count : ((shape 9 2).tips ++ (shape 9 3).tips).length = 412 ∧
    ((shape 9 2).tips ++ (shape 9 3).tips).Nodup := by
  decide +kernel

/-! ### Queries -/

def tipQuery (j n : Nat) (t : Node × Node × Node) : Query :=
  wireCircuit 1 (by decide) 1 3 0 (leafOf j) 0 n [t.1, t.2.1, t.2.2]

def joinQuery (j : Nat) (a b : Node) : Query :=
  wireCircuit 1 (by decide) 2 3 0 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 [a, b]

def agree (j : Nat) (x y : Node) : Bool :=
  x.toNat % 2^120 % modulus j == y.toNat % 2^120 % modulus j

/-! ### State -/

/-- An entry: its value and the indices of its inputs in the children's lists (0, 0 at a leaf,
whose index is the nonce). -/
structure Ent where
  v : Node
  li : Nat
  ri : Nat
  deriving Inhabited

inductive St
  | tip (es : List Ent)
  | join (es : List Ent) (l r : St) (s : Nat) (q : List (Nat × Nat))

namespace St
def es : St → List Ent
  | tip es => es
  | join es _ _ _ _ => es
def init : Shape → St
  | .tip _ => .tip []
  | .join _ l r => .join [] (init l) (init r) 0 []
def at' (st : St) (i : Nat) : Node := (st.es.getD i default).v
def twins : St → Bool
  | tip es => !decide (es.map Ent.v).Nodup
  | join es l r _ _ => !decide (es.map Ent.v).Nodup || twins l || twins r
end St

/-- A selected node with how it was made: a leaf with its nonce, or a join of two. -/
inductive Tree
  | low (v : Node) (j nonce : Nat)
  | up (v : Node) (j : Nat) (l r : Tree)

def Tree.val : Tree → Node
  | .low v _ _ => v
  | .up v _ _ _ => v

def pick : Shape → St → Nat → Tree
  | .tip j, st, i => .low (st.at' i) j i
  | .join j sl sr, .join es l r _ _, i =>
    .up (St.at' (.join es l r 0 []) i) j (pick sl l (es.getD i default).li)
      (pick sr r (es.getD i default).ri)
  | .join j _ _, st, i => .low (st.at' i) j i

theorem pick_val (S : Shape) (st : St) (i : Nat) : (pick S st i).val = st.at' i := by
  cases S with
  | tip j => rfl
  | join j sl sr =>
    cases st with
    | tip es => rfl
    | join es l r s q => rfl

/-! ### The lazy pass -/

/-- Pairs found by half-step `s` over the children's lists, older partners first. -/
def newP (j : Nat) (X Y : List Ent) (s : Nat) : List (Nat × Nat) :=
  if s % 2 = 0 then
    match X[s / 2]? with
    | none => []
    | some x => ((List.range (min (s / 2) Y.length)).filter fun i =>
        agree j x.v (Y.getD i default).v).map fun i => (s / 2, i)
  else
    match Y[s / 2]? with
    | none => []
    | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun i =>
        agree j (X.getD i default).v y.v).map fun i => (i, s / 2)

structure Half where
  l : St
  r : St
  s : Nat
  q : List (Nat × Nat)

def fillP (j : Nat) (nl nr : St → OracleComp HashSpec (Bool × St)) :
    Nat → Half → OracleComp HashSpec (Bool × Half)
  | 0, h => pure (!h.q.isEmpty, h)
  | f + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.s % 2 = 0 then do
      let x ← nl h.l
      if x.1 then fillP j nl nr f ⟨x.2, h.r, h.s + 1, newP j x.2.es h.r.es h.s⟩
      else pure (false, { h with l := x.2 })
    else do
      let x ← nr h.r
      if x.1 then fillP j nl nr f ⟨h.l, x.2, h.s + 1, newP j h.l.es x.2.es h.s⟩
      else pure (false, { h with r := x.2 })

def askP (j : Nat) (l r : St) (p : Nat × Nat) : OracleComp HashSpec Ent := do
  let a ← hQuery (joinQuery j (l.at' p.1) (r.at' p.2))
  pure ⟨merkleNodeOf a, p.1, p.2⟩

def tipP (T : List (Node × Node × Node)) (j n : Nat) : OracleComp HashSpec Ent := do
  let a ← hQuery (tipQuery j n (T.getD (leafOf j) default))
  pure ⟨merkleNodeOf a, 0, 0⟩

def nextP (T : List (Node × Node × Node)) : Shape → St → OracleComp HashSpec (Bool × St)
  | .tip j, .tip es =>
    if es.length < 5 then do
      let e ← tipP T j es.length
      pure (true, .tip (es ++ [e]))
    else pure (false, .tip es)
  | .join j tl tr, .join es l r s q =>
    if es.length < capAt j then do
      let x ← fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap) ⟨l, r, s, q⟩
      match x.1, x.2.q with
      | true, p :: q' => do
        let e ← askP j x.2.l x.2.r p
        pure (true, .join (es ++ [e]) x.2.l x.2.r x.2.s q')
      | _, _ => pure (false, .join es x.2.l x.2.r x.2.s x.2.q)
    else pure (false, .join es l r s q)
  | _, st => pure (false, st)

inductive Outcome
  | picked (a b : Tree)
  | retry (h : Half)

def rootShapes : Shape × Shape := (shape 9 2, shape 9 3)

/-- The result of the root once its children have been read. -/
def decide1 (h : Half) : Outcome :=
  match h.q with
  | p :: _ =>
    if h.l.twins || h.r.twins then .retry h
    else .picked (pick rootShapes.1 h.l p.1) (pick rootShapes.2 h.r p.2)
  | [] => .retry h

def firstPass (T : List (Node × Node × Node)) : OracleComp HashSpec Outcome := do
  let x ← fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (rootShapes.1.cap + rootShapes.2.cap)
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
  pure (decide1 x.2)

def Outcome.pair? : Outcome → Option (Tree × Tree)
  | .picked a b => some (a, b)
  | .retry _ => none

/-- The first pass as a scan of the retained top. -/
def scan : Scan where
  Out := Tree × Tree
  run T := Outcome.pair? <$> firstPass T
  pair o := (o.1.val, o.2.val)

/-! ### Invariants -/

/-- Every entry value is below `131 * 2^120`. -/
def St.Small : St → Prop
  | .tip es => ∀ e ∈ es, InMerkle e.v
  | .join es l r _ _ => (∀ e ∈ es, InMerkle e.v) ∧ l.Small ∧ r.Small

theorem St.small_es {st : St} (h : st.Small) : ∀ e ∈ st.es, InMerkle e.v := by
  cases st with
  | tip es => exact h
  | join es l r s q => exact h.1

theorem St.small_at {st : St} (h : st.Small) (i : Nat) : InMerkle (st.at' i) := by
  unfold St.at'
  by_cases hi : i < st.es.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact st.small_es h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    show (0 : Node).toNat < _
    decide

theorem init_small : ∀ S : Shape, (St.init S).Small
  | .tip _ => fun _ h => absurd h List.not_mem_nil
  | .join _ l r => ⟨fun _ h => absurd h List.not_mem_nil, init_small l, init_small r⟩

/-- A child step keeps `Small`. -/
def Keeps (h : Hash) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st, st.Small → (evalWithAnswerFn h (n st)).2.Small

/-- Every queued pair agrees at `j` and indexes existing entries. -/
def Half.Good (j : Nat) (x : Half) : Prop :=
  x.l.Small ∧ x.r.Small ∧
    ∀ p ∈ x.q, agree j (x.l.at' p.1) (x.r.at' p.2) = true

theorem newP_agree (j : Nat) (X Y : List Ent) (s : Nat) :
    ∀ p ∈ newP j X Y s, agree j ((X.getD p.1 default).v) ((Y.getD p.2 default).v) = true := by
  intro p hp
  unfold newP at hp
  split at hp
  · split at hp
    · exact absurd hp List.not_mem_nil
    · rename_i x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hf := (List.mem_filter.mp hi).2
      simpa [List.getD_eq_getElem?_getD, hx] using hf
  · split at hp
    · exact absurd hp List.not_mem_nil
    · rename_i y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hf := (List.mem_filter.mp hi).2
      simpa [List.getD_eq_getElem?_getD, hy] using hf

theorem fillP_small (h : Hash) (j : Nat) (nl nr : St → OracleComp HashSpec (Bool × St))
    (kl : Keeps h nl) (kr : Keeps h nr) :
    ∀ (f : Nat) (x : Half), x.l.Small → x.r.Small →
      (evalWithAnswerFn h (fillP j nl nr f x)).2.l.Small ∧
        (evalWithAnswerFn h (fillP j nl nr f x)).2.r.Small
  | 0, _, hl, hr => ⟨hl, hr⟩
  | f + 1, x, hl, hr => by
    unfold fillP
    split
    · exact ⟨hl, hr⟩
    · split
      · simp only [evalWithAnswerFn_bind]
        generalize hy : evalWithAnswerFn h (nl x.l) = y
        have sl : y.2.Small := hy ▸ kl x.l hl
        split
        · exact fillP_small h j nl nr kl kr f _ sl hr
        · exact ⟨sl, hr⟩
      · simp only [evalWithAnswerFn_bind]
        generalize hy : evalWithAnswerFn h (nr x.r) = y
        have sr : y.2.Small := hy ▸ kr x.r hr
        split
        · exact fillP_small h j nl nr kl kr f _ hl sr
        · exact ⟨hl, sr⟩

theorem fillP_good (h : Hash) (j : Nat) (nl nr : St → OracleComp HashSpec (Bool × St))
    (kl : Keeps h nl) (kr : Keeps h nr) :
    ∀ (f : Nat) (x : Half), x.Good j → (evalWithAnswerFn h (fillP j nl nr f x)).2.Good j
  | 0, x, hx => hx
  | f + 1, x, hx => by
    unfold fillP
    split
    · exact hx
    · rename_i hq
      have qe : x.q = [] := by simpa using hq
      split
      · simp only [evalWithAnswerFn_bind]
        generalize hy : evalWithAnswerFn h (nl x.l) = y
        have sl : y.2.Small := hy ▸ kl x.l hx.1
        split
        · exact fillP_good h j nl nr kl kr f _ ⟨sl, hx.2.1, newP_agree j _ _ _⟩
        · exact ⟨sl, hx.2.1, fun p hp => by simp [qe] at hp⟩
      · simp only [evalWithAnswerFn_bind]
        generalize hy : evalWithAnswerFn h (nr x.r) = y
        have sr : y.2.Small := hy ▸ kr x.r hx.2.1
        split
        · exact fillP_good h j nl nr kl kr f _ ⟨hx.1, sr, newP_agree j _ _ _⟩
        · exact ⟨hx.1, sr, fun p hp => by simp [qe] at hp⟩

theorem nextP_keeps (h : Hash) (T : List (Node × Node × Node)) :
    ∀ S : Shape, Keeps h (nextP T S)
  | .tip j => by
    intro st hs
    cases st with
    | tip es =>
      unfold nextP
      split
      · simp only [tipP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        intro e he
        rcases List.mem_append.mp he with e1 | e1
        · exact hs e e1
        · rw [List.mem_singleton.mp e1]; exact inMerkle_merkleNodeOf _
      · exact hs
    | join es l r s q => exact hs
  | .join j tl tr => by
    have kl := nextP_keeps h T tl
    have kr := nextP_keeps h T tr
    intro st hs
    cases st with
    | tip es => exact hs
    | join es l r s q =>
      unfold nextP
      split
      · simp only [evalWithAnswerFn_bind]
        have sm := fillP_small h j (nextP T tl) (nextP T tr) kl kr (tl.cap + tr.cap)
          ⟨l, r, s, q⟩ hs.2.1 hs.2.2
        generalize evalWithAnswerFn h (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
          ⟨l, r, s, q⟩) = x at sm
        split
        · simp only [askP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          refine ⟨?_, sm.1, sm.2⟩
          intro e he
          rcases List.mem_append.mp he with e1 | e1
          · exact hs.1 e e1
          · rw [List.mem_singleton.mp e1]; exact inMerkle_merkleNodeOf _
        · exact ⟨hs.1, sm.1, sm.2⟩
      · exact hs

theorem decide1_picked {x : Half} (g : x.Good 1) {a b : Tree} (e : decide1 x = .picked a b) :
    InMerkle a.val ∧ InMerkle b.val ∧ agree 1 a.val b.val = true := by
  unfold decide1 at e
  split at e
  · rename_i p q hq
    split at e
    · cases e
    · cases e
      rw [pick_val, pick_val]
      exact ⟨x.l.small_at g.1 _, x.r.small_at g.2.1 _, g.2.2 p (by rw [hq]; exact List.mem_cons_self ..)⟩
  · cases e

theorem firstPass_picked (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (firstPass T) = .picked a b) :
    a.val.toNat < 131 * 2^120 ∧ b.val.toNat < 131 * 2^120 ∧
      a.val.toNat % 2^120 % 2^19 = b.val.toNat % 2^120 % 2^19 := by
  have g := fillP_good h 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (nextP_keeps h T _) (nextP_keeps h T _) (rootShapes.1.cap + rootShapes.2.cap)
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
    ⟨init_small _, init_small _, fun p hp => absurd hp List.not_mem_nil⟩
  unfold firstPass at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  obtain ⟨ha, hb, ag⟩ := decide1_picked g e
  refine ⟨ha, hb, ?_⟩
  have m : modulus 1 = 2^19 := rfl
  unfold agree at ag
  rw [m] at ag
  exact beq_iff_eq.mp ag

end Alias29.U2752.Top
