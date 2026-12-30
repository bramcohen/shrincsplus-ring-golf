import Uniform2752InteriorBandFreshBasic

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
  unfold FreshBound
  rw [Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh.basic_max hu live]
  refine ⟨le_max_left _ _,fun x _ y hy => ?_⟩
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_comm _ (q:ℚ),← mul_assoc]
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (freshHits_le u x s y hy)) (by positivity))
    (by positivity)

#print axioms freshHits_le
#print axioms unsupported_zero
#print axioms fresh_bound
end
end Uniform2752InteriorBandRates
