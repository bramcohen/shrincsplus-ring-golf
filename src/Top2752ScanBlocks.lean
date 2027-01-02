import Top2752Recovery
import Top2752ScanCalls
import Top2752Blocks
import KeygenSearchCharge

/-!
# Compression blocks of both passes of the 2,752 HT3 scan

Statement.

* `tipQuery_blocks`, `joinQuery_blocks`: every query of the scan is one block.
* `nextP_blocks` / `fillP_blocks`: the first pass in compression blocks: every block adds
  exactly one entry (the `compBlocks` form of `Top2752ScanCalls.nextP_calls`).
* `batchNode_blocks`: the recovery step at node `j` costs at most `bnd j - |es_j|` blocks, where
  `bnd j` is 5 at a leaf and `2 * capAt j` at a join (the lazy continuation up to the cap, then at
  most `capAt j` new pairs), provided `|es_j| ≤ capAt j`.
* `fullPass_blocks : compBlocks h (fullPass T) ≤ 117080` for every hash `h` and triples `T`:
  first-pass entries plus recovery blocks are at most `Σ bnd j = 5·412 + 2·57510`.
* `scanFull_blocks : Top.scanBlocks scanFull sk h ≤ 412 + 18 + twoPass`, the `cap` input of
  `Local.allowance_budget` for `scanFull`, under every hash.

What is tied to the image: nothing beyond `Top2752Scan` and `Top2752Recovery`; these are facts
about their Lean functions.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Top (twoPass twoPass_eq)
set_option autoImplicit false

/-! ### One block a query -/

theorem tipQuery_blocks (j n : Nat) (t : Node × Node × Node) : (tipQuery j n t).blocks = 1 := by
  unfold tipQuery Alias29.Images.FieldTree.wireCircuit
  exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks _ _ _

theorem joinQuery_blocks (j : Nat) (a b : Node) : (joinQuery j a b).blocks = 1 := by
  unfold joinQuery Alias29.Images.FieldTree.wireCircuit
  exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks _ _ _

variable (h : Hash) (T : List (Node × Node × Node))

theorem tipP_blocks (j n : Nat) : compBlocks h (tipP T j n) = 1 := by
  simp only [tipP, compBlocks_bind, compBlocks_pure]
  rw [show compBlocks h (Alias29.Contest.hQuery (tipQuery j n (T.getD (leafOf j) default))) =
    (tipQuery j n (T.getD (leafOf j) default)).blocks from
    ShrincsGolfCandidate.S2795.Scheme.compBlocks_hQuery h _, tipQuery_blocks]

theorem askP_blocks (j : Nat) (l r : St) (p : Nat × Nat) : compBlocks h (askP j l r p) = 1 := by
  simp only [askP, compBlocks_bind, compBlocks_pure]
  rw [show compBlocks h (Alias29.Contest.hQuery (joinQuery j (l.at' p.1) (r.at' p.2))) =
    (joinQuery j (l.at' p.1) (r.at' p.2)).blocks from
    ShrincsGolfCandidate.S2795.Scheme.compBlocks_hQuery h _, joinQuery_blocks]

theorem askB_blocks (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    compBlocks h (askB j le re p) = 1 := by
  simp only [askB, compBlocks_bind, compBlocks_pure]
  rw [show compBlocks h (Alias29.Contest.hQuery (joinQuery j (atE le p.1) (atE re p.2))) =
    (joinQuery j (atE le p.1) (atE re p.2)).blocks from
    ShrincsGolfCandidate.S2795.Scheme.compBlocks_hQuery h _, joinQuery_blocks]

/-! ### The first pass -/

def CountedB (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  CountedBy h (fun _ => compBlocks h) S n

theorem fillP_blocks (j : Nat) (sl sr : Shape) (nl nr : St → OracleComp HashSpec (Bool × St))
    (cl : CountedB h sl nl) (cr : CountedB h sr nr) :
    ∀ (f : Nat) (x : Half), St.Capped sl x.l → St.Capped sr x.r →
      compBlocks h (fillP j nl nr f x) + x.l.size + x.r.size =
        (evalWithAnswerFn h (fillP j nl nr f x)).2.l.size +
          (evalWithAnswerFn h (fillP j nl nr f x)).2.r.size ∧
      St.Capped sl (evalWithAnswerFn h (fillP j nl nr f x)).2.l ∧
      St.Capped sr (evalWithAnswerFn h (fillP j nl nr f x)).2.r :=
  fillP_countedBy h (fun _ => compBlocks h) (fun p k => compBlocks_bind h p k)
    (fun a => compBlocks_pure h a) j sl sr nl nr cl cr

theorem nextP_blocks : ∀ S : Shape, CountedB h S (nextP T S) :=
  nextP_countedBy h T (fun _ => compBlocks h) (fun p k => compBlocks_bind h p k)
    (fun a => compBlocks_pure h a) (tipP_blocks h T) (askP_blocks h)

/-! ### The recovery step at one node -/

/-- The block allowance of node `j` over both passes. -/
def bnd (j : Nat) : Nat := if 412 ≤ j then 5 else 2 * capAt j

theorem capAt_tip {j : Nat} (hj : 412 ≤ j) : capAt j = 5 := by
  unfold capAt Uniform2752.Top.cap; rw [if_neg (by omega)]

theorem tipsB_blocks (j : Nat) : ∀ (m : Nat) (es : List Ent), compBlocks h (tipsB T j m es) = m
  | 0, es => rfl
  | m + 1, es => by
    simp only [tipsB]
    rw [compBlocks_bind, tipP_blocks, tipsB_blocks j m]
    omega

theorem moreB_blocks (j n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)), es.length ≤ n →
      compBlocks h (moreB j n le re X Y fuel es s q) + es.length ≤ n
  | 0, es, _, _, hl => by simp only [moreB, compBlocks_pure]; omega
  | fuel + 1, es, s, q, hl => by
    unfold moreB
    split
    · simp only [compBlocks_pure]; omega
    · rename_i hn
      split
      · rename_i p q'
        rw [compBlocks_bind, askB_blocks]
        have := moreB_blocks j n le re X Y fuel (es ++ [evalWithAnswerFn h (askB j le re p)]) s q'
          (by rw [List.length_append, List.length_singleton]; omega)
        rw [List.length_append, List.length_singleton] at this
        omega
      · split
        · exact moreB_blocks j n le re X Y fuel es (s + 1) _ hl
        · simp only [compBlocks_pure]; omega

theorem useB_blocks (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      compBlocks h (useB j le re F ps es out) ≤ ps.length
  | [], _, _ => by simp [useB]
  | p :: ps, es, out => by
    unfold useB
    split
    · rename_i i _
      have := useB_blocks j le re F ps es (out ++ [i])
      simp only [List.length_cons]; omega
    · rw [compBlocks_bind, askB_blocks]
      have := useB_blocks j le re F ps (es ++ [evalWithAnswerFn h (askB j le re p)])
        (out ++ [es.length])
      simp only [List.length_cons]; omega

theorem batchNode_blocks (j : Nat) (H : Heap) (hj : (H j).es.length ≤ capAt j) :
    compBlocks h (batchNode T j H) + (H j).es.length ≤ bnd j := by
  unfold batchNode bnd
  split
  · rename_i hle
    rw [compBlocks_bind, tipsB_blocks, compBlocks_pure]
    have := capAt_tip hle
    omega
  · rename_i hlt
    simp only
    rw [compBlocks_bind, compBlocks_bind]
    have a := moreB_blocks h j (capAt j) (H (2 * j)).es (H (2 * j + 1)).es
      ((H (2 * j)).es.take (H (2 * j)).done) ((H (2 * j + 1)).es.take (H (2 * j + 1)).done)
      (capAt j + (H (2 * j)).done + (H (2 * j + 1)).done) (H j).es (H j).s (H j).q hj
    generalize evalWithAnswerFn h (moreB j (capAt j) (H (2 * j)).es (H (2 * j + 1)).es
      ((H (2 * j)).es.take (H (2 * j)).done) ((H (2 * j + 1)).es.take (H (2 * j + 1)).done)
      (capAt j + (H (2 * j)).done + (H (2 * j + 1)).done) (H j).es (H j).s (H j).q) = F
    have b := useB_blocks h j (H (2 * j)).es (H (2 * j + 1)).es F
      ((pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use).take
        (capAt j)) F []
    have c := List.length_take_le (capAt j)
      (pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use)
    simp only [compBlocks_pure]
    omega

theorem batchNode_other (j : Nat) (H : Heap) (k : Nat) (hk : k ≠ j) :
    evalWithAnswerFn h (batchNode T j H) k = H k := by
  unfold batchNode
  split <;> simp [evalWithAnswerFn_bind, setH, hk]

/-! ### All nodes -/

theorem batchDown_blocks : ∀ (n : Nat) (H : Heap),
    (∀ k, 2 ≤ k → k < n + 2 → (H k).es.length ≤ capAt k) →
      compBlocks h (batchDown T n H) + ∑ k ∈ Finset.Ico 2 (n + 2), (H k).es.length ≤
        ∑ k ∈ Finset.Ico 2 (n + 2), bnd k
  | 0, H, _ => by simp [batchDown]
  | n + 1, H, hc => by
    simp only [batchDown]
    rw [compBlocks_bind]
    have node := batchNode_blocks h T (n + 2) H (hc _ (by omega) (by omega))
    have same : ∀ k ∈ Finset.Ico 2 (n + 2),
        (evalWithAnswerFn h (batchNode T (n + 2) H) k).es.length = (H k).es.length := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [batchNode_other h T _ H k (by omega)]
    have ih := batchDown_blocks n (evalWithAnswerFn h (batchNode T (n + 2) H)) (by
      intro k h2 hk
      rw [batchNode_other h T _ H k (by omega)]
      exact hc k h2 (by omega))
    rw [Finset.sum_congr rfl same] at ih
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2),
      Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
    omega

/-! ### The flattened first-pass state -/

def Shape.nodes : Shape → List Nat
  | .tip j => [j]
  | .join j l r => j :: (l.nodes ++ r.nodes)

/-- `Capped` with the leaf cap read from `capAt`. -/
def St.CappedAt : Shape → St → Prop
  | .tip j, .tip es => es.length ≤ capAt j
  | .join j sl sr, .join es l r _ _ => es.length ≤ capAt j ∧ St.CappedAt sl l ∧ St.CappedAt sr r
  | _, _ => False

theorem cappedAt_of_capped : ∀ (S : Shape) (st : St), St.Capped S st →
    (∀ j ∈ S.tips, 412 ≤ j) → St.CappedAt S st
  | .tip j, .tip es, hc, ht => by
    have h412 := ht j (by simp [Shape.tips])
    show es.length ≤ capAt j
    rw [capAt_tip h412]; exact hc
  | .tip _, .join _ _ _ _ _, hc, _ => absurd hc (by simp [St.Capped])
  | .join _ _ _, .tip _, hc, _ => absurd hc (by simp [St.Capped])
  | .join j sl sr, .join es l r _ _, hc, ht =>
    ⟨hc.1, cappedAt_of_capped sl l hc.2.1 fun i hi => ht i (by simp [Shape.tips, hi]),
      cappedAt_of_capped sr r hc.2.2 fun i hi => ht i (by simp [Shape.tips, hi])⟩

theorem flatten_outside : ∀ (S : Shape) (st : St) (H : Heap) (k : Nat), k ∉ S.nodes →
    flatten S st H k = H k
  | .tip j, .tip es, H, k, hk => by
    simp only [Shape.nodes, List.mem_singleton] at hk
    simp [flatten, setH, hk]
  | .tip _, .join _ _ _ _ _, _, _, _ => rfl
  | .join _ _ _, .tip _, _, _, _ => rfl
  | .join j sl sr, .join es l r s q, H, k, hk => by
    simp only [Shape.nodes, List.mem_cons, List.mem_append, not_or] at hk
    simp only [flatten]
    rw [flatten_outside sr r _ k hk.2.2, flatten_outside sl l _ k hk.2.1]
    simp [setH, hk.1]

theorem flatten_capped : ∀ (S : Shape) (st : St) (H : Heap), St.CappedAt S st →
    (∀ k, (H k).es.length ≤ capAt k) → ∀ k, (flatten S st H k).es.length ≤ capAt k
  | .tip j, .tip es, H, hc, hH, k => by
    simp only [flatten, setH]
    split
    · rename_i e; subst e; exact hc
    · exact hH k
  | .tip _, .join _ _ _ _ _, _, hc, _, _ => absurd hc (by simp [St.CappedAt])
  | .join _ _ _, .tip _, _, hc, _, _ => absurd hc (by simp [St.CappedAt])
  | .join j sl sr, .join es l r s q, H, hc, hH, k => by
    simp only [flatten]
    refine flatten_capped sr r _ hc.2.2 (flatten_capped sl l _ hc.2.1 ?_) k
    intro i
    simp only [setH]
    split
    · rename_i e; subst e; exact hc.1
    · exact hH i

theorem sum_setH (D : Finset Nat) (H : Heap) (j : Nat) (x : NodeB) (hj : j ∈ D)
    (e : (H j).es = []) :
    ∑ k ∈ D, (setH H j x k).es.length = ∑ k ∈ D, (H k).es.length + x.es.length := by
  rw [← Finset.add_sum_erase D _ hj, ← Finset.add_sum_erase D _ hj, e]
  have : ∑ k ∈ D.erase j, (setH H j x k).es.length = ∑ k ∈ D.erase j, (H k).es.length :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_erase] at hk
      simp [setH, hk.1]
  rw [this]
  simp [setH]
  omega

theorem flatten_sum : ∀ (S : Shape) (st : St) (H : Heap) (D : Finset Nat), St.CappedAt S st →
    S.nodes.Nodup → (∀ k ∈ S.nodes, k ∈ D) → (∀ k ∈ S.nodes, (H k).es = []) →
    ∑ k ∈ D, (flatten S st H k).es.length = ∑ k ∈ D, (H k).es.length + st.size
  | .tip j, .tip es, H, D, _, _, hD, he => by
    simp only [flatten]
    rw [sum_setH D H j _ (hD j (by simp [Shape.nodes])) (he j (by simp [Shape.nodes]))]
    rfl
  | .tip _, .join _ _ _ _ _, _, _, hc, _, _, _ => absurd hc (by simp [St.CappedAt])
  | .join _ _ _, .tip _, _, _, hc, _, _, _ => absurd hc (by simp [St.CappedAt])
  | .join j sl sr, .join es l r s q, H, D, hc, nd, hD, he => by
    simp only [Shape.nodes, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nd
    obtain ⟨⟨jl, jr⟩, ndl, ndr, disj⟩ := nd
    simp only [flatten]
    have e1 := sum_setH D H j ⟨es, s, q, 0, []⟩ (hD j (by simp [Shape.nodes]))
      (he j (by simp [Shape.nodes]))
    have e2 := flatten_sum sl l (setH H j ⟨es, s, q, 0, []⟩) D hc.2.1 ndl
      (fun k hk => hD k (by simp [Shape.nodes, hk]))
      (fun k hk => by
        have : k ≠ j := fun e => jl (e ▸ hk)
        simp only [setH, if_neg this]
        exact he k (by simp [Shape.nodes, hk]))
    have e3 := flatten_sum sr r (flatten sl l (setH H j ⟨es, s, q, 0, []⟩)) D hc.2.2 ndr
      (fun k hk => hD k (by simp [Shape.nodes, hk]))
      (fun k hk => by
        have hl : k ∉ sl.nodes := fun m => disj k m k hk rfl
        rw [flatten_outside sl l _ k hl]
        have : k ≠ j := fun e => jr (e ▸ hk)
        simp only [setH, if_neg this]
        exact he k (by simp [Shape.nodes, hk]))
    rw [e3, e2, e1]
    have : (⟨es, s, q, 0, []⟩ : NodeB).es.length = es.length := rfl
    show _ = _ + (es.length + l.size + r.size)
    omega

/-! ### Both passes -/

theorem nodes_shape_succ (f j : Nat) : (shape (f + 1) j).nodes =
    if j < 412 then j :: ((shape f (2 * j)).nodes ++ (shape f (2 * j + 1)).nodes) else [j] := by
  simp only [shape]
  split <;> rfl

theorem div_desc : ∀ (f j k : Nat), k ∈ (shape f j).nodes → ∃ t, k / 2 ^ t = j
  | 0, j, k, hk => ⟨0, by
      simp only [shape, Shape.nodes, List.mem_singleton] at hk
      simp [hk]⟩
  | f + 1, j, k, hk => by
    rw [nodes_shape_succ] at hk
    split at hk
    · simp only [List.mem_cons, List.mem_append] at hk
      rcases hk with e | hl | hr
      · exact ⟨0, by simp [e]⟩
      · obtain ⟨t, ht⟩ := div_desc f _ k hl
        exact ⟨t + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, ht]; omega⟩
      · obtain ⟨t, ht⟩ := div_desc f _ k hr
        exact ⟨t + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, ht]; omega⟩
    · simp only [List.mem_singleton] at hk
      exact ⟨0, by simp [hk]⟩

theorem div_two_le (n c : Nat) (hc : 1 ≤ c) : n / 2 ^ c ≤ n / 2 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

/-- No index lies below both children of `j ≥ 1`. -/
theorem sib (j k a b : Nat) (hj : 1 ≤ j) (ha : k / 2 ^ a = 2 * j) (hb : k / 2 ^ b = 2 * j + 1) :
    False := by
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, ← Nat.div_div_eq_div_mul, ha] at hb
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, Nat.div_one] at hb; omega
    · have := div_two_le (2 * j) c hc; omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, ← Nat.div_div_eq_div_mul, hb] at ha
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, Nat.div_one] at ha; omega
    · have := div_two_le (2 * j + 1) c hc; omega

theorem nodes_nodup : ∀ (f j : Nat), 1 ≤ j → (shape f j).nodes.Nodup
  | 0, j, _ => by simp [shape, Shape.nodes]
  | f + 1, j, hj => by
    rw [nodes_shape_succ]
    split
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, ⟨nodes_nodup f _ (by omega), nodes_nodup f _ (by omega), ?_⟩⟩
      · simp only [List.mem_append, not_or]
        constructor
        · intro m
          obtain ⟨t, ht⟩ := div_desc f _ _ m
          have := Nat.div_le_self j (2 ^ t)
          omega
        · intro m
          obtain ⟨t, ht⟩ := div_desc f _ _ m
          have := Nat.div_le_self j (2 ^ t)
          omega
      · intro a ha b hb e
        subst e
        obtain ⟨t1, h1⟩ := div_desc _ _ _ ha
        obtain ⟨t2, h2⟩ := div_desc _ _ _ hb
        exact sib j a t1 t2 hj h1 h2
    · exact List.nodup_singleton j

theorem nodes_lt : ∀ (f j k : Nat), j < 824 → k ∈ (shape f j).nodes → k < 824
  | 0, j, k, hj, hk => by
    simp only [shape, Shape.nodes, List.mem_singleton] at hk
    omega
  | f + 1, j, k, hj, hk => by
    rw [nodes_shape_succ] at hk
    split at hk
    · simp only [List.mem_cons, List.mem_append] at hk
      rcases hk with e | hl | hr
      · omega
      · exact nodes_lt f _ k (by omega) hl
      · exact nodes_lt f _ k (by omega) hr
    · simp only [List.mem_singleton] at hk
      omega

theorem root_nodes :
    (rootShapes.1.nodes ++ rootShapes.2.nodes).Nodup ∧
      ∀ k ∈ rootShapes.1.nodes ++ rootShapes.2.nodes, 2 ≤ k ∧ k < 824 := by
  show ((shape 9 2).nodes ++ (shape 9 3).nodes).Nodup ∧
    ∀ k ∈ (shape 9 2).nodes ++ (shape 9 3).nodes, 2 ≤ k ∧ k < 824
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨nodes_nodup 9 2 (by omega), nodes_nodup 9 3 (by omega), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨t1, h1⟩ := div_desc _ _ _ ha
    obtain ⟨t2, h2⟩ := div_desc _ _ _ hb
    exact sib 1 a t1 t2 le_rfl h1 h2
  · intro k hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · obtain ⟨t, ht⟩ := div_desc _ _ _ hk
      have := Nat.div_le_self k (2 ^ t)
      exact ⟨by omega, nodes_lt 9 2 k (by omega) hk⟩
    · obtain ⟨t, ht⟩ := div_desc _ _ _ hk
      have := Nat.div_le_self k (2 ^ t)
      exact ⟨by omega, nodes_lt 9 3 k (by omega) hk⟩

theorem sum_cut (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Ico a c, bnd k = ∑ k ∈ Finset.Ico a b, bnd k + ∑ k ∈ Finset.Ico b c, bnd k :=
  (Finset.sum_Ico_consecutive _ hab hbc).symm

private def subBnd : Nat → Nat
  | 0 => 0
  | n + 1 => subBnd n + bnd (n + 2)

private theorem subBnd_eq (n : Nat) : subBnd n = ∑ k ∈ Finset.Ico 2 (n + 2), bnd k := by
  induction n with
  | zero => simp [subBnd]
  | succ n ih => rw [subBnd, ih, Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]

set_option maxRecDepth 8000 in
theorem bnd_total : ∑ k ∈ Finset.Ico 2 824, bnd k = 117080 := by
  rw [← subBnd_eq 822]; decide +kernel

theorem root_tips : ∀ j ∈ rootShapes.1.tips ++ rootShapes.2.tips, 412 ≤ j :=
  fun j hj => (shape_tips j hj).1

theorem recover_blocks (x : Half) (hl : St.Capped rootShapes.1 x.l)
    (hr : St.Capped rootShapes.2 x.r) :
    compBlocks h (recover T x) + x.l.size + x.r.size ≤ 117080 := by
  have tl := cappedAt_of_capped _ _ hl fun j hj => root_tips j (List.mem_append_left _ hj)
  have tr := cappedAt_of_capped _ _ hr fun j hj => root_tips j (List.mem_append_right _ hj)
  obtain ⟨nd, inD⟩ := root_nodes
  rw [List.nodup_append] at nd
  obtain ⟨nd1, nd2, disj⟩ := nd
  have capped : ∀ k, (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)
      k).es.length ≤ capAt k :=
    flatten_capped _ _ _ tr (flatten_capped _ _ _ tl (fun _ => Nat.zero_le _))
  have mem : ∀ k ∈ rootShapes.1.nodes ++ rootShapes.2.nodes, k ∈ Finset.Ico 2 824 :=
    fun k hk => Finset.mem_Ico.mpr (inD k hk)
  have s1 := flatten_sum rootShapes.1 x.l (fun _ => emptyNode) (Finset.Ico 2 824) tl nd1
    (fun k hk => mem k (List.mem_append_left _ hk)) (fun _ _ => rfl)
  have s2 := flatten_sum rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)
    (Finset.Ico 2 824) tr nd2 (fun k hk => mem k (List.mem_append_right _ hk))
    (fun k hk => by
      rw [flatten_outside _ _ _ k (fun m => disj k m k hk rfl)]
      rfl)
  have zero : ∑ k ∈ Finset.Ico 2 824, ((fun _ => emptyNode : Heap) k).es.length = 0 := by
    simp [emptyNode]
  have down := batchDown_blocks h T 822
    (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)) fun k _ _ => capped k
  rw [show (822 + 2 : Nat) = 824 from rfl, bnd_total] at down
  unfold recover
  rw [compBlocks_bind, compBlocks_pure]
  omega

theorem decide1_retry {x y : Half} (e : decide1 x = .retry y) : y = x := by
  unfold decide1 at e
  split at e
  · split at e
    · cases e; rfl
    · cases e
  · cases e; rfl

set_option linter.constructorNameAsVariable false in
theorem fullPass_blocks : compBlocks h (fullPass T) ≤ 117080 := by
  obtain ⟨c1, k1, k2⟩ := fillP_blocks h 1 rootShapes.1 rootShapes.2 (nextP T rootShapes.1)
    (nextP T rootShapes.2) (nextP_blocks h T _) (nextP_blocks h T _)
    (rootShapes.1.cap + rootShapes.2.cap) ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
    (init_capped _) (init_capped _)
  have z1 := init_size rootShapes.1
  have z2 := init_size rootShapes.2
  simp only at c1
  unfold fullPass firstPass
  rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure]
  generalize evalWithAnswerFn h (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (rootShapes.1.cap + rootShapes.2.cap)
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) = x at c1 k1 k2
  cases hd : decide1 x.2 with
  | picked a b =>
    simp only [compBlocks_pure]
    have := size_le _ _ k1
    have := size_le _ _ k2
    have := capTotal_root
    omega
  | retry y =>
    simp only
    have e := decide1_retry hd
    subst e
    have := recover_blocks h T x.2 k1 k2
    omega

theorem scanFull_blocks (sk : SecretKey) :
    Top.scanBlocks scanFull sk h ≤ 412 + 18 + twoPass := by
  rw [twoPass_eq]
  unfold Top.scanBlocks
  exact (fullPass_blocks h _).trans (by omega)

#print axioms fullPass_blocks
#print axioms scanFull_blocks
end Alias29.U2752.Top
