import Uniform2754HighSourceOrderedEventOrdLineDecK4
import Uniform2754HighSourceOrderedEventOrdLineStage1K3
/-!
Counting along the stage-2 decomposition (danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineDecK4 (`blocksAuxD`, `dposIn`) and OrdLineStage1K3 (`hvCnt`).

`dblCnt D m i`: the number of doubled sites of a window.  `blocksAuxD_pos`: every stretch has length at least `1`;
`blocksAuxD_sum`: the stretch lengths sum to the heavy count of the window; `blocksAuxD_dsum`: the doubled positions of
the stretches count the doubled sites of the window; `GoodBlk` / `blocksAuxD_good`: under `DblOk` the doubled positions of
every stretch are inside it, distinct and pairwise at distance `2` (the side conditions of Amine's bounds on
`dblProdK4` / `pairProdK4`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Counting along the stage-2 decomposition -/

/-- The number of doubled sites of the window `[i, i + m)`. -/
def dblCnt (D : ℕ → Bool) (m i : ℕ) : ℕ := ∑ d ∈ Finset.range m, if D (i + d) = true then 1 else 0

theorem dposIn_length (D : ℕ → Bool) (i : ℕ) : ∀ L, (dposIn D L i).length = dblCnt D L i := by
  intro L
  induction L with
  | zero => simp [dposIn, dblCnt]
  | succ L ih =>
    unfold dposIn dblCnt at *
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    congr 1
    by_cases h : D (i + L) = true
    · simp [h]
    · simp [h]

theorem blocksAuxD_pos (p : Pat) (D : ℕ → Bool) : ∀ k m i, ∀ b ∈ blocksAuxD p D k m i, 1 ≤ b.1 := by
  intro k
  induction k with
  | zero => intro m i b hb; simp [blocksAuxD] at hb
  | succ k ih =>
    intro m i b hb
    cases m with
    | zero => simp [blocksAuxD] at hb
    | succ m =>
      by_cases hv : p.hv i = true
      · have hblk : blocksAuxD p D (k + 1) (m + 1) i =
            (hrCap p (m + 1) i, dposIn D (hrCap p (m + 1) i) i) ::
              blocksAuxD p D k (m + 1 - hrCap p (m + 1) i) (i + hrCap p (m + 1) i) := by
          simp [blocksAuxD, hv]
        rw [hblk, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact (hrCap_pos_iff p m i).2 hv
        · exact ih _ _ b hb
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by simp [blocksAuxD, hv']
        rw [hblk] at hb
        exact ih _ _ b hb

/-- The stretch lengths sum to the heavy count of the window. -/
theorem blocksAuxD_sum (p : Pat) (D : ℕ → Bool) : ∀ k m i, m ≤ k →
    ((blocksAuxD p D k m i).map Prod.fst).sum = hvCnt p m i := by
  intro k
  induction k with
  | zero =>
    intro m i hm
    have : m = 0 := by omega
    subst this
    simp [blocksAuxD, hvCnt]
  | succ k ih =>
    intro m i hm
    cases m with
    | zero => simp [blocksAuxD, hvCnt]
    | succ m =>
      by_cases hv : p.hv i = true
      · obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        obtain ⟨hspec1, _⟩ := hrCap_spec p (m + 1) i
        rw [hLdef] at hspec1
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = (L, dposIn D L i) :: blocksAuxD p D k (m + 1 - L) (i + L) := by
          simp [blocksAuxD, hv, hLdef]
        rw [hblk, List.map_cons, List.sum_cons, ih (m + 1 - L) (i + L) (by omega)]
        unfold hvCnt
        have hsplit := Finset.sum_range_add (fun d => if p.hv (i + d) = true then 1 else 0) L (m + 1 - L)
        rw [show L + (m + 1 - L) = m + 1 by omega] at hsplit
        rw [hsplit]
        congr 1
        · have hone : ∀ d ∈ Finset.range L, (if p.hv (i + d) = true then 1 else 0) = 1 := by
            intro d hd
            rw [Finset.mem_range] at hd
            rw [if_pos (hspec1 d hd)]
          rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        · apply Finset.sum_congr rfl
          intro d _
          rw [show i + (L + d) = i + L + d by omega]
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by simp [blocksAuxD, hv']
        rw [hblk, ih m (i + 1) (by omega)]
        unfold hvCnt
        have hsplit := Finset.sum_range_add (fun d => if p.hv (i + d) = true then 1 else 0) 1 m
        rw [show 1 + m = m + 1 by omega] at hsplit
        rw [hsplit, Finset.sum_range_one]
        simp only [Nat.add_zero, hv', Bool.false_eq_true, if_false, zero_add]
        apply Finset.sum_congr rfl
        intro d _
        rw [show i + (1 + d) = i + 1 + d by omega]

/-- The doubled positions of the stretches count the doubled sites of the window. -/
theorem blocksAuxD_dsum (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true) : ∀ k m i, m ≤ k →
    ((blocksAuxD p D k m i).map (fun b => b.2.length)).sum = dblCnt D m i := by
  intro k
  induction k with
  | zero =>
    intro m i hm
    have : m = 0 := by omega
    subst this
    simp [blocksAuxD, dblCnt]
  | succ k ih =>
    intro m i hm
    cases m with
    | zero => simp [blocksAuxD, dblCnt]
    | succ m =>
      by_cases hv : p.hv i = true
      · obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = (L, dposIn D L i) :: blocksAuxD p D k (m + 1 - L) (i + L) := by
          simp [blocksAuxD, hv, hLdef]
        rw [hblk, List.map_cons, List.sum_cons, ih (m + 1 - L) (i + L) (by omega), dposIn_length]
        unfold dblCnt
        have hsplit := Finset.sum_range_add (fun d => if D (i + d) = true then 1 else 0) L (m + 1 - L)
        rw [show L + (m + 1 - L) = m + 1 by omega] at hsplit
        rw [hsplit]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        rw [show i + (L + d) = i + L + d by omega]
      · have hv' : p.hv i = false := by simpa using hv
        have hDi : D i = false := by
          by_contra hc; have := hDhv i (by simpa using hc); rw [this] at hv'; exact absurd hv' (by simp)
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by simp [blocksAuxD, hv']
        rw [hblk, ih m (i + 1) (by omega)]
        unfold dblCnt
        have hsplit := Finset.sum_range_add (fun d => if D (i + d) = true then 1 else 0) 1 m
        rw [show 1 + m = m + 1 by omega] at hsplit
        rw [hsplit, Finset.sum_range_one]
        simp only [Nat.add_zero, hDi, Bool.false_eq_true, if_false, zero_add]
        apply Finset.sum_congr rfl
        intro d _
        rw [show i + (1 + d) = i + 1 + d by omega]

/-- A block is good when its doubled positions are inside the stretch, distinct, and pairwise at distance `2`. -/
def GoodBlk (b : ℕ × List ℕ) : Prop :=
  b.2.Nodup ∧ (∀ q ∈ b.2, q < b.1) ∧ ∀ q ∈ b.2, ∀ q' ∈ b.2, q = q' ∨ q' = q + 2 ∨ q = q' + 2

theorem blocksAuxD_good (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) : ∀ k m i, ∀ b ∈ blocksAuxD p D k m i, GoodBlk b := by
  intro k
  induction k with
  | zero => intro m i b hb; simp [blocksAuxD] at hb
  | succ k ih =>
    intro m i b hb
    cases m with
    | zero => simp [blocksAuxD] at hb
    | succ m =>
      by_cases hv : p.hv i = true
      · have hblk : blocksAuxD p D (k + 1) (m + 1) i =
            (hrCap p (m + 1) i, dposIn D (hrCap p (m + 1) i) i) ::
              blocksAuxD p D k (m + 1 - hrCap p (m + 1) i) (i + hrCap p (m + 1) i) := by
          simp [blocksAuxD, hv]
        rw [hblk, List.mem_cons] at hb
        rcases hb with rfl | hb
        · refine ⟨dposIn_nodup D _ i, fun q hq => ((mem_dposIn D _ i q).1 hq).1, fun q hq q' hq' => ?_⟩
          rcases hD.two _ _ ((mem_dposIn D _ i q).1 hq).2 ((mem_dposIn D _ i q').1 hq').2 with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        · exact ih _ _ b hb
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by simp [blocksAuxD, hv']
        rw [hblk] at hb
        exact ih _ _ b hb

#print axioms blocksAuxD_sum
#print axioms blocksAuxD_dsum
#print axioms blocksAuxD_good

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
