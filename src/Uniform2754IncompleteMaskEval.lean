import Uniform2754IncompleteCells
import Uniform2754IncompleteSolve
/-!
Kernel evaluation of the mask products of the Incomplete suffix (judeallred-f1, CH40b).

A table `T : P2` holds one number per cell `(j, e)` (names, early names); digit `l` of the number
in base `2^W` is the numerator of the coefficient with `l` reused names, over `2^D · 2^(11 l)`
(`cval`).  The scale `2^(11 l)` is the return fee of a reused name, so that every coefficient of
the slot polynomials at load 28 is at least one unit and `D = 64` fraction bits keep each
coefficient to a relative `2^-64`.

`maskPoly` multiplies the slot polynomials of a failure mask one slot at a time, each slot seeing
the names chosen by the slots before it (`a + j1`).  `mask_step` is one multiplication: if `M`
bounds the product so far and `Sp p` bounds the slot at every `p`, a table `T` bounds the next
product as soon as

* every cell of `M`, `Sp p` and `T` has at most 30 digits, each below `2^Bb` (`cellsOk`, one
  `Nat.land` per cell), and
* `T * 2^D` dominates the exact product `twist M Sp a`, cell by cell and digit by digit
  (`tabRound`: one comparison and one `Nat.land` per cell, `dg_le_of_round`).

The exact product is computed with one multiplication per pair of cells: the `l` coefficients
multiply inside the numbers (`dg_sum_mul`), and `W = 640` leaves room for every carry-free sum.
`Bnd T f N` is the statement used downstream: `f ≤ cval T` at `j ≤ N` and `l, e ≤ 29`.
-/
namespace Uniform2754.IncompleteMaskEval

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteSlots

/-- Digit width (irreducible, so that the elaborator never evaluates `2 ^ W`). -/
@[irreducible] def W : ℕ := 640
/-- Fraction bits. -/
@[irreducible] def D : ℕ := 64
/-- Digit bound of a stored table. -/
@[irreducible] def Bb : ℕ := 304

theorem W_eq : W = 640 := by unfold W; rfl
theorem D_eq : D = 64 := by unfold D; rfl
theorem Bb_eq : Bb = 304 := by unfold Bb; rfl

/-- The polynomial of a table. -/
def cval (T : P2) : SPoly := fun j l e => (dg W (look T j e) l : ℚ≥0) / (2 ^ D * 2 ^ (11 * l))

/-- `T` bounds `f` at `j ≤ N` and `l, e ≤ 29`. -/
def Bnd (T : P2) (f : SPoly) (N : ℕ) : Prop := ∀ j ≤ N, ∀ l ≤ 29, ∀ e ≤ 29, f j l e ≤ cval T j l e

/-! ### Cell bounds -/

/-- One cell: at most 30 digits, each below `2^Bb` (`H` is `hm W Bb 30`). -/
def cellOk (H x : ℕ) : Bool := decide (x < 2 ^ (W * 30)) && (x &&& H) == 0

/-- Every cell of a table. -/
def cellsOk (H : ℕ) (T : P2) : Bool := T.all fun row => row.all (cellOk H)

theorem cellOk_spec (x : ℕ) (h : cellOk (hm W Bb 30) x = true) :
    x < (2 ^ W) ^ 30 ∧ ∀ l, dg W x l < 2 ^ Bb := by
  unfold cellOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h1 : x < (2 ^ W) ^ 30 := by rw [← pow_mul]; exact h.1
  exact ⟨h1, dg_lt_of_land W Bb (by rw [W_eq, Bb_eq]; norm_num) x 30 h1 h.2⟩

theorem cellsOk_spec (T : P2) (h : cellsOk (hm W Bb 30) T = true) (j e : ℕ) :
    look T j e < (2 ^ W) ^ 30 ∧ ∀ l, dg W (look T j e) l < 2 ^ Bb := by
  unfold cellsOk at h
  rw [List.all_eq_true] at h
  unfold look
  by_cases hj : j < T.length
  · have hr := h (T.getD j []) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    rw [List.all_eq_true] at hr
    by_cases he : e < (T.getD j []).length
    · exact cellOk_spec _ (hr _ (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he))
    · rw [getD_ge _ e 0 (by omega)]
      exact ⟨by positivity, fun l => by unfold dg; simp⟩
  · rw [getD_ge T j [] (by omega)]
    exact ⟨by positivity, fun l => by unfold dg; simp⟩

/-! ### The rounding check, cell by cell -/

/-- One cell: `y * 2^D` dominates `x` digit by digit (`H` is `hm W (W - 1) 60`). -/
def cellRound (H x y : ℕ) : Bool := decide (x ≤ y * 2 ^ D) && ((y * 2 ^ D - x) &&& H) == 0

def rowRound (H : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: xs, ys, e => (decide (29 < e) || cellRound H x (ys.headD 0)) && rowRound H xs ys.tail (e + 1)

/-- Every cell of `E` at `j ≤ N`, `e ≤ 29` against the same cell of `T`. -/
def tabRound (H N : ℕ) : P2 → P2 → ℕ → Bool
  | [], _, _ => true
  | r :: rs, ts, j => (decide (N < j) || rowRound H r (ts.headD []) 0) && tabRound H N rs ts.tail (j + 1)

theorem getD_tail {α : Type} (ys : List α) (e : ℕ) (d : α) : ys.tail.getD e d = ys.getD (e + 1) d := by
  cases ys <;> simp

theorem getD_zero_headD {α : Type} (ys : List α) (d : α) : ys.getD 0 d = ys.headD d := by
  cases ys <;> simp

theorem rowRound_spec (H : ℕ) (xs ys : List ℕ) (e0 : ℕ) (h : rowRound H xs ys e0 = true) (e : ℕ)
    (he : e0 + e ≤ 29) : xs.getD e 0 = 0 ∨ cellRound H (xs.getD e 0) (ys.getD e 0) = true := by
  induction xs generalizing ys e0 e with
  | nil => left; simp
  | cons x xs ih =>
    unfold rowRound at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases e with
    | zero =>
      right
      rcases h.1 with h1 | h1
      · omega
      · rw [List.getD_cons_zero, getD_zero_headD]; exact h1
    | succ e =>
      have := ih ys.tail (e0 + 1) h.2 e (by omega)
      rw [List.getD_cons_succ, ← getD_tail]; exact this

theorem tabRound_spec (H N : ℕ) (E T : P2) (j0 : ℕ) (h : tabRound H N E T j0 = true) (j : ℕ)
    (hj : j0 + j ≤ N) (e : ℕ) (he : e ≤ 29) :
    look E j e = 0 ∨ cellRound H (look E j e) (look T j e) = true := by
  induction E generalizing T j0 j with
  | nil => left; simp [look]
  | cons r rs ih =>
    unfold tabRound at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero =>
      rcases h.1 with h1 | h1
      · omega
      · have := rowRound_spec H r (T.headD []) 0 h1 e (by omega)
        unfold look; rw [List.getD_cons_zero, getD_zero_headD]; exact this
    | succ j =>
      have := ih T.tail (j0 + 1) h.2 j (by omega)
      unfold look; rw [List.getD_cons_succ, ← getD_tail]; exact this

/-! ### The product -/

/-- The exact product of `M` by the slot tables `Sp`, slot `a + j1` against row `j1` of `M`. -/
def twist (M : P2) (Sp : ℕ → P2) (a : ℕ) : P2 :=
  sumIdx2 (fun j1 row => shiftJ2 j1 (sumIdx2 (fun e1 c => shiftE2 e1 (scale2 c (Sp (a + j1)))) row 0)) M 0

/-- A sum over a list prefix, with the indices beyond `j` dropped, is a sum over `range (j + 1)`. -/
theorem sum_ite_range (L j : ℕ) (g : ℕ → ℕ) (hg : ∀ i, L ≤ i → g i = 0) :
    ∑ i ∈ range L, (if i ≤ j then g i else 0) = ∑ i ∈ range (j + 1), g i := by
  rw [← sum_filter]
  refine sum_subset (fun i hi => ?_) (fun i hi hn => ?_)
  · simp only [mem_filter, mem_range] at hi ⊢; omega
  · simp only [mem_filter, mem_range, not_and, not_le] at hi hn
    by_cases h : i < L
    · exact absurd (by omega) (not_lt.mpr (le_of_lt (hn h)))
    · exact hg i (by omega)

theorem look_twist (M : P2) (Sp : ℕ → P2) (a j e : ℕ) :
    look (twist M Sp a) j e = ∑ j1 ∈ range (j + 1), ∑ e1 ∈ range (e + 1),
      look M j1 e1 * look (Sp (a + j1)) (j - j1) (e - e1) := by
  unfold twist
  rw [look_sumIdx2 _ [] M 0 j e]
  simp only [zero_add, look_shiftJ2]
  rw [sum_ite_range M.length j]
  · refine sum_congr rfl fun j1 _ => ?_
    rw [look_sumIdx2 _ 0 _ 0 (j - j1) e]
    simp only [zero_add, look_shiftE2, look_scale2]
    rw [sum_ite_range _ e]
    · rfl
    · intro i hi
      rw [getD_ge _ i 0 hi, zero_mul]
  · intro i hi
    rw [look_sumIdx2 _ 0 _ 0 (j - i) e, getD_ge M i [] hi]
    simp

/-- Two table coefficients multiply into one over `2^D · 2^D · 2^(11 l)`. -/
theorem cval_mul_cval (A B l1 l : ℕ) (h : l1 ≤ l) :
    (dg W A l1 : ℚ≥0) / (2 ^ D * 2 ^ (11 * l1)) * ((dg W B (l - l1) : ℚ≥0) / (2 ^ D * 2 ^ (11 * (l - l1))))
      = ((dg W A l1 * dg W B (l - l1) : ℕ) : ℚ≥0) / (2 ^ D * 2 ^ D * 2 ^ (11 * l)) := by
  rw [div_mul_div_comm, Nat.cast_mul]
  congr 1
  have : 11 * l = 11 * l1 + 11 * (l - l1) := by rw [← Nat.mul_add, Nat.add_sub_cancel' h]
  rw [this, pow_add]
  ring

/-- **One multiplication.** -/
theorem mask_step (S : ℕ → ℕ → SPoly) (i : ℕ) (rest : List ℕ) (a : ℕ) (ha : a ≤ 29)
    (M T : P2) (Sp : ℕ → P2)
    (hM : Bnd M (maskPoly S rest a) (29 - a)) (hMok : cellsOk (hm W Bb 30) M = true)
    (hS : ∀ p, p ≤ 29 → Bnd (Sp p) (S i p) (29 - p))
    (hSok : ∀ p, p ≤ 29 → cellsOk (hm W Bb 30) (Sp p) = true)
    (hTok : cellsOk (hm W Bb 30) T = true)
    (hc : tabRound (hm W (W - 1) 60) (29 - a) (twist M Sp a) T 0 = true) :
    Bnd T (maskPoly S (i :: rest) a) (29 - a) := by
  intro j hj l hl e he
  -- the exact product of the tables
  set s := range (j + 1) ×ˢ range (e + 1) with hs
  let A : ℕ × ℕ → ℕ := fun k => look M k.1 k.2
  let B : ℕ × ℕ → ℕ := fun k => look (Sp (a + k.1)) (j - k.1) (e - k.2)
  have hA : ∀ k ∈ s, A k < (2 ^ W) ^ (29 + 1) := fun k _ => (cellsOk_spec M hMok _ _).1
  have hB : ∀ k ∈ s, B k < (2 ^ W) ^ (29 + 1) := fun k hk => by
    rw [hs, mem_product, mem_range, mem_range] at hk
    exact (cellsOk_spec _ (hSok (a + k.1) (by omega)) _ _).1
  have hcard : s.card ≤ 900 := by
    rw [hs, card_product, card_range, card_range]
    have h1 : j + 1 ≤ 30 := by omega
    have h2 : e + 1 ≤ 30 := by omega
    exact le_trans (Nat.mul_le_mul h1 h2) (by norm_num)
  have hconv : ∀ k ∈ s, ∀ l', conv (dg W (A k)) (dg W (B k)) l' ≤ 30 * (2 ^ Bb * 2 ^ Bb) := by
    intro k hk l'
    exact conv_le _ _ 29 _ _ (fun i' hi' => dg_zero_of_lt W _ 30 i' (hA k hk) hi')
      (fun i' => le_of_lt ((cellsOk_spec M hMok _ _).2 i'))
      (fun i' => by
        rw [hs, mem_product, mem_range, mem_range] at hk
        exact le_of_lt ((cellsOk_spec _ (hSok (a + k.1) (by omega)) _ _).2 i')) l'
  have hsum : ∀ l', ∑ k ∈ s, conv (dg W (A k)) (dg W (B k)) l' < 2 ^ (W - 1) := by
    intro l'
    calc ∑ k ∈ s, conv (dg W (A k)) (dg W (B k)) l' ≤ ∑ k ∈ s, 30 * (2 ^ Bb * 2 ^ Bb) :=
          sum_le_sum fun k hk => hconv k hk l'
      _ = s.card * (30 * (2 ^ Bb * 2 ^ Bb)) := by rw [sum_const, smul_eq_mul]
      _ ≤ 900 * (30 * (2 ^ Bb * 2 ^ Bb)) := Nat.mul_le_mul_right _ hcard
      _ = 27000 * 2 ^ 608 := by rw [← pow_add, Bb_eq]; ring
      _ < 2 ^ 15 * 2 ^ 608 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ 623 := by rw [← pow_add]
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by rw [W_eq]; norm_num)
  have hW : (2 : ℕ) ^ (W - 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hE : look (twist M Sp a) j e = ∑ k ∈ s, A k * B k := by
    rw [look_twist, hs, sum_product]
  have hEval := sum_mul_eq_val W 29 s A B hA hB
  have hdig : ∀ l', dg W (look (twist M Sp a) j e) l' = ∑ k ∈ s, conv (dg W (A k)) (dg W (B k)) l' := by
    intro l'
    rw [hE]
    exact dg_sum_mul W 29 s A B hA hB (fun l'' => lt_of_lt_of_le (hsum l'') hW) l'
  -- digit `l` of the exact product against `T`
  have hround : dg W (look (twist M Sp a) j e) l ≤ dg W (look T j e) l * 2 ^ D := by
    rcases tabRound_spec _ _ _ _ 0 hc j (by omega) e he with h0 | h1
    · rw [h0]; unfold dg; simp
    · unfold cellRound at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have hT := cellsOk_spec T hTok j e
      have hElt : look (twist M Sp a) j e < (2 ^ W) ^ 60 := by
        rw [hE, hEval]
        exact lt_of_lt_of_le (val_lt W _ _ fun l'' => lt_of_lt_of_le (hsum l'') hW)
          (Nat.pow_le_pow_right (by positivity) (by norm_num))
      have hT60 : look T j e < (2 ^ W) ^ 60 :=
        lt_of_lt_of_le hT.1 (Nat.pow_le_pow_right (by positivity) (by norm_num))
      have hTc : look T j e * 2 ^ D < (2 ^ W) ^ 60 := by
        calc look T j e * 2 ^ D < (2 ^ W) ^ 30 * 2 ^ D := Nat.mul_lt_mul_of_pos_right hT.1 (by positivity)
          _ ≤ (2 ^ W) ^ 30 * (2 ^ W) ^ 30 := Nat.mul_le_mul_left _ (by
              rw [← pow_mul, D_eq, W_eq]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
          _ = (2 ^ W) ^ 60 := by rw [← pow_add]
      refine dg_le_of_round W 60 (by rw [W_eq]; norm_num) _ _ _ hElt hTc (fun l'' => ?_) hT60 (fun l'' => ?_) h1.1 h1.2 l
      · rw [hdig]; exact hsum l''
      · calc dg W (look T j e) l'' * 2 ^ D < 2 ^ Bb * 2 ^ D :=
              Nat.mul_lt_mul_of_pos_right (hT.2 l'') (by positivity)
          _ ≤ 2 ^ W := by rw [← pow_add, Bb_eq, D_eq, W_eq]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  -- the chain in `ℚ≥0`
  have hpos : (0 : ℚ≥0) < 2 ^ D * 2 ^ D * 2 ^ (11 * l) := by positivity
  calc maskPoly S (i :: rest) a j l e
      = ∑ j1 ∈ range (j + 1), ∑ l1 ∈ range (l + 1), ∑ e1 ∈ range (e + 1),
          maskPoly S rest a j1 l1 e1 * S i (a + j1) (j - j1) (l - l1) (e - e1) := rfl
    _ ≤ ∑ j1 ∈ range (j + 1), ∑ l1 ∈ range (l + 1), ∑ e1 ∈ range (e + 1),
          cval M j1 l1 e1 * cval (Sp (a + j1)) (j - j1) (l - l1) (e - e1) := by
        refine sum_le_sum fun j1 hj1 => sum_le_sum fun l1 hl1 => sum_le_sum fun e1 he1 => ?_
        rw [mem_range] at hj1 hl1 he1
        exact mul_le_mul' (hM j1 (by omega) l1 (by omega) e1 (by omega))
          (hS (a + j1) (by omega) (j - j1) (by omega) (l - l1) (by omega) (e - e1) (by omega))
    _ = ∑ j1 ∈ range (j + 1), ∑ e1 ∈ range (e + 1), ∑ l1 ∈ range (l + 1),
          ((dg W (look M j1 e1) l1 * dg W (look (Sp (a + j1)) (j - j1) (e - e1)) (l - l1) : ℕ) : ℚ≥0)
            / (2 ^ D * 2 ^ D * 2 ^ (11 * l)) := by
        refine sum_congr rfl fun j1 _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun e1 _ => sum_congr rfl fun l1 hl1 => ?_
        exact cval_mul_cval _ _ l1 l (by rw [mem_range] at hl1; omega)
    _ = ((∑ k ∈ s, conv (dg W (A k)) (dg W (B k)) l : ℕ) : ℚ≥0) / (2 ^ D * 2 ^ D * 2 ^ (11 * l)) := by
        rw [hs, sum_product, Nat.cast_sum, sum_div]
        refine sum_congr rfl fun j1 _ => ?_
        rw [Nat.cast_sum, sum_div]
        refine sum_congr rfl fun e1 _ => ?_
        unfold conv
        rw [Nat.cast_sum, sum_div]
    _ = (dg W (look (twist M Sp a) j e) l : ℚ≥0) / (2 ^ D * 2 ^ D * 2 ^ (11 * l)) := by rw [hdig]
    _ ≤ ((dg W (look T j e) l * 2 ^ D : ℕ) : ℚ≥0) / (2 ^ D * 2 ^ D * 2 ^ (11 * l)) := by
        gcongr
    _ = cval T j l e := by
        unfold cval
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

#print axioms mask_step

end Uniform2754.IncompleteMaskEval
