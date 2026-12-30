import Uniform2752InteriorBandSiteBill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! InteriorHistory2752 §2. Count all owner intervals and remove one.
The lower bound by q applies only at a supported date. -/
namespace Uniform2752InteriorBandRates
noncomputable section
set_option autoImplicit false

def nh (n y : ℕ) := (n + 2048 - y) / 2049

def freshHits (u x s y : ℕ) :=
  nh (u * 2^s) y - (nh ((x+1) * 2^s) y - nh (x * 2^s) y)

theorem freshHits_le (u x s y : ℕ) (hy : y < 2049) :
    freshHits u x s y ≤ (u * 2^s + 2048) / 2049 - 2^s / 2049 := by
  unfold freshHits nh
  rw [Nat.add_mul, one_mul]
  omega

def FreshBound (u q s : ℕ) : Prop :=
  (q : ℚ) ≤ value (basic u q s) ∧
  ∀ x < u, ∀ y < 2049,
    2048 * (freshHits u x s y : ℚ) / (((u-1 : ℕ) : ℚ) * 2^s) ≤
      value (basic u q s) / q

theorem unsupported_zero {u q s : ℕ} (h : u * 2^s ≤ 1024) :
    value (basic u q s) = 0 := by
  simp [value,basic,h]

theorem fresh_bound {u q s : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (live : 1024 < u * 2^s) :
    FreshBound u q s := by
  let hits := (u * 2^s + 2048) / 2049 - 2^s / 2049
  let d := (u-1) * 2^s
  have dp : 0 < d := Nat.mul_pos (by omega) (by positivity)
  have dr : 0 < (d : ℚ) := by exact_mod_cast dp
  have qr : 0 < (q : ℚ) := by exact_mod_cast hq
  have both : (q : ℚ) ≤ value (basic u q s) ∧
      (q : ℚ) * 2048 * hits ≤ value (basic u q s) * d := by
    rw [basic, if_neg (Nat.not_le_of_lt live)]
    change (q : ℚ) ≤ value (if q*d ≥ q*2048*hits then (q,1) else (q*2048*hits,d)) ∧
      (q : ℚ)*2048*hits ≤ value (if q*d ≥ q*2048*hits then (q,1) else (q*2048*hits,d)) * d
    split
    · rename_i h
      simp only [value,Nat.cast_one,div_one,le_refl,true_and]
      exact_mod_cast h
    · rename_i h
      simp only [value,Nat.cast_mul]
      constructor
      · apply (le_div_iff₀ dr).mpr
        exact_mod_cast (Nat.lt_of_not_ge h).le
      · rw [div_mul_cancel₀ _ dr.ne']
  refine ⟨both.1, fun x _ y hy => ?_⟩
  have hit : (freshHits u x s y : ℚ) ≤ hits := by
    exact_mod_cast freshHits_le u x s y hy
  have de : ((u-1 : ℕ) : ℚ) * 2^s = (d : ℚ) := by simp [d]
  rw [de]
  apply (div_le_div_iff₀ dr qr).mpr
  refine le_trans ?_ both.2
  rw [mul_comm _ (q : ℚ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hit (by positivity)

#print axioms freshHits_le
#print axioms unsupported_zero
#print axioms fresh_bound
end
end Uniform2752InteriorBandRates
