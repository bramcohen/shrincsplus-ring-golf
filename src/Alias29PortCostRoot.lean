import Alias29PortCostLevel

/-! The root pair, powers of the rate, and tables for whole trees. -/

open Finset BigOperators

namespace Alias29.SearchCost
open ShrincsGolfCandidate.Match

open Shp Pair

lemma Kadd (s : ℕ) : Ky Nat.add s = s := by
  change (s + 1) / 2 + s / 2 = s; omega

lemma bonf (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ m : ℕ, (1 - x) ^ m ≤ 1 - m * x + m ^ 2 * x ^ 2 / 2
  | 0 => by simp
  | m + 1 => by
    have ih := bonf x h0 h1 m
    have h2 : (1 - x) ^ (m + 1) ≤ (1 - m * x + m ^ 2 * x ^ 2 / 2) * (1 - x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    refine h2.trans ?_
    push_cast
    have : 0 ≤ (m : ℝ) ^ 2 * x ^ 3 := by positivity
    nlinarith [sq_nonneg x]

lemma ur_ok (b s : ℕ) : pr2 b 1 s ≤ (ur (2 ^ b) (Ky Nat.add s) : ℕ) / W := by
  rw [Kadd]
  have w := W_pos
  have S0 := S_pos
  set n := (s + 1) / 2 with hn
  set m := s / 2 with hm
  set c := 2 ^ b with hc
  have e : ur c s = cond (Nat.ble n (min c 8191)) (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n / W + 1) W := rfl
  rw [e]
  cases h : Nat.ble n (min c 8191)
  · rw [cond_false, div_self w.ne']; exact pr2_le _ _ _
  · have h := Nat.le_of_ble_eq_true h
    have hnc : n ≤ c := h.trans (min_le_left _ _)
    have hn13 : n < 2 ^ 13 := lt_of_le_of_lt (h.trans (min_le_right _ _)) (by norm_num)
    have hmn : m ≤ n := by omega
    have c0 : 0 < c := by positivity
    have c0' : (0 : ℝ) < c := by exact_mod_cast c0
    have mc : (m : ℝ) ≤ c := by exact_mod_cast hmn.trans hnc
    have nc : (n : ℝ) ≤ c := by exact_mod_cast hnc
    set t : ℝ := 1 - m / c + m ^ 2 / (2 * c ^ 2) with ht
    have t1 : (1 - 1 / (Fintype.card (Fin (2 ^ b)) : ℝ)) ^ m ≤ t := by
      have := bonf (1 / c) (by positivity) (by rw [div_le_one c0']; exact_mod_cast c0) m
      simp only [Fintype.card_fin]
      refine this.trans (le_of_eq ?_)
      rw [ht]; field_simp
    have ht1 : t ≤ 1 := by
      have : (m : ℝ) ^ 2 / (2 * c ^ 2) ≤ m / c := by
        rw [div_le_div_iff₀ (by positivity) c0']
        have : (m : ℝ) * (m * c) ≤ m * (c * c * 2) := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
        nlinarith
      rw [ht]; linarith
    have key := pT_one_le (R := Fin (2 ^ b)) n m (by simpa using hnc) t ht1 t1
    simp only [Fintype.card_fin] at key
    set y : ℝ := t + (1 - t) * (n / ((2 ^ b : ℕ) : ℝ)) with hy
    have tp : 0 ≤ t := le_trans (by
      simp only [Fintype.card_fin]
      have : 1 / ((2 ^ b : ℕ) : ℝ) ≤ 1 := by rw [div_le_one c0']; exact_mod_cast c0
      exact pow_nonneg (by linarith) _) t1
    have y0 : 0 ≤ y := add_nonneg tp (mul_nonneg (by linarith) (by positivity))
    set d := S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c) with hd
    have m2 : m * m ≤ 2 * c * m := Nat.mul_le_mul_right m (by omega)
    have dle : (d : ℝ) ≤ S * (1 - y) := by
      have h1 : (d : ℝ) ≤ ((S * ((2 * c * m - m * m) * (c - n)) : ℕ) : ℝ) / ((2 * c * c * c : ℕ) : ℝ) := Nat.cast_div_le
      refine h1.trans (le_of_eq ?_)
      push_cast [Nat.cast_sub m2, Nat.cast_sub hnc]
      rw [hy, ht, show (((2 : ℕ) ^ b : ℕ) : ℝ) = c from rfl]
      field_simp
      ring
    have hyS : y * S ≤ ((S - d : ℕ) : ℝ) := by
      have : (S : ℝ) ≤ ((S - d : ℕ) : ℝ) + d := by exact_mod_cast (le_tsub_add : S ≤ S - d + d)
      linarith
    have hp := pwU_ge y0 hyS 13 n hn13
    set R := pwU (S - d) 13 n
    have h3 : R < W * (R / W + 1) := Nat.lt_mul_div_succ _ (by decide)
    have h3' : (R : ℝ) ≤ W * ((R / W + 1 : ℕ) : ℝ) := by exact_mod_cast h3.le
    have SW : (S : ℝ) = W * W := by norm_num [S, W]
    refine key.trans ?_
    rw [cond_true, le_div_iff₀ w]
    have : y ^ n * W * W ≤ ((R / W + 1 : ℕ) : ℝ) * W := by
      rw [mul_assoc, ← SW]; linarith
    exact le_of_mul_le_mul_right this w

/-- Growing table that starts at 1. -/
def Tb (A : List ℕ) : Prop := Mon A ∧ A.getD 0 0 = S

lemma rt_ok {z : ℝ} {zn b C R : ℕ} {A B : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (hA : Tb A) (hB : Tb B)
    (h : rt zn b C A B R = true) : (C < A.length ∧ C < B.length) ∧ rhs (2 * C) b (cost z A B) 1 ≤ R / S := by
  simp only [rt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have w := W_pos
  have K1 : ∀ s, 2 ≤ s → Ky Nat.add s < Ky Nat.add (s + 1) := fun s _ => by rw [Kadd, Kadd]; omega
  have hg := grid_ok Nat.add (by linarith) hzn h3 h1 h2
  refine ⟨⟨h1, h2⟩, rhs_of_inv (R := _) ?_ (Nat.le_of_ble_eq_true h4)⟩
  exact run_ok (cost_mono hz hA.1 hB.1 h1 h2) (pr2_anti b 1) (fun s _ => ur_ok b s) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h => by rw [Kadd, Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact pr2_le _ _ _)

/-! ### Whole trees -/

/-- Rule `(b, i, j, C, m, k)`: children of kinds `i`, `j` with lists of at most `C`, matched in `b` bits, give a
node of kind `k`, for lists of at most `m`. -/
abbrev Rl := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ


end Alias29.SearchCost
