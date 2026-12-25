import PaidRetry2752
import OfferAllowance2752

/-! Section 3.3. Exact integer thresholds for the constant continuation
test `Fits`. These are conditional price scenarios at the real block rate.
Failing a test does not imply a signing budget violation. -/

namespace Alias29.SignRetry.PaidLoop.Allowance
open ShrincsGolf Alias29.Contest
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
open Uniform2752.Offers.Bounds (powLower lower_le_pow low high rates)
open Uniform2752.Bridge (strict)
noncomputable section
set_option autoImplicit false

/-- The product of the four published strict multipliers. -/
def strictOffers : ℚ :=
  let sr (l : Nat) := (strict.SR l : ℚ) / 10^10
  sr 0 * sr 1 * sr 2 * sr 3

/-- Divide the one-step inequality by the continuation price before
rounding. This keeps the large skip term independent of the rounding
error on both the issue and the continuation. -/
private def test {K : Type} [Field K] (z issue retry v : K) :=
  (1 - 1/120000) * z + (1/120000 - 1/10^10) * (issue / v) + 1/10^10 * retry

private def lo (n : Nat) := powLower low 22 n
private def hi (n : Nat) := powUpper high 22 n

private def Checks (q : ℚ) (n r r' : Nat) : Prop :=
  0 ≤ q ∧ n+1 < 2^22 ∧ r < 2^22 ∧ r' < 2^22 ∧
  0 < lo room ∧ q * hi n ≤ lo room ∧
  test high (q * hi n) (hi r) (lo room) ≤ 1 ∧
  1 < test low (q * lo (n+1)) (lo r') (hi room)

private instance (q : ℚ) (n r r' : Nat) : Decidable (Checks q n r r') := by
  unfold Checks
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem checked : Checks 1 3127756 3127756 3127757 ∧
    Checks 1 3190991 2500000 2500000 ∧ Checks strictOffers 2949350 2500000 2500000 := by
  decide +kernel

private theorem sandwich {n : Nat} (cap : n < 2^22) :
    (lo n : ℝ) ≤ blockRate BUDGET_SIGN ^ n ∧ blockRate BUDGET_SIGN ^ n ≤ (hi n : ℝ) := by
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by norm_num [low]) rates.1 _)
    rw [← Rat.cast_pow]
    exact Rat.cast_le.mpr (lower_le_pow _ (by norm_num [low]) _ _ cap)
  · refine (pow_le_pow_left₀ (zero_le_one.trans (blockRate_one _)) rates.2 _).trans ?_
    rw [← Rat.cast_pow]
    exact Rat.cast_le.mpr (pow_le_upper _ (by norm_num [high]) _ _ cap)

private theorem test_mono {z z' i i' r r' v v' : ℝ} (hz : z ≤ z') (hi : i ≤ i')
    (hr : r ≤ r') (hv : v' ≤ v) (nn : 0 ≤ i') (pos : 0 < v') :
    test z i r v ≤ test z' i' r' v' := by
  unfold test
  linarith only [hz, div_le_div₀ nn hi pos hv, hr]

private theorem step_iff (i r : ℝ) :
    test (blockRate BUDGET_SIGN) i r value2752 ≤ 1 ↔
    (1 - 1/120000) * blockRate BUDGET_SIGN * value2752 +
      (1/120000 - 1/10^10) * i + 1/10^10 * r * value2752 ≤ value2752 := by
  have pos : 0 < value2752 := zero_lt_one.trans_le (one_le_pow₀ (blockRate_one _))
  rw [← mul_le_mul_iff_left₀ pos, test, add_mul, add_mul, mul_assoc _ (i / value2752),
    div_mul_cancel₀ _ pos.ne', one_mul]

private theorem cast_test (z i r v : ℚ) :
    ((test z i r v : ℚ) : ℝ) = test (z : ℝ) i r v := by
  unfold test
  push_cast
  rfl

private theorem limit (q : ℚ) (retry : Nat → Nat) (mono : Monotone retry) (n : Nat)
    (ok : Checks q n (retry n) (retry (n+1))) (m : Nat) :
    Fits ((q : ℝ) * blockRate BUDGET_SIGN ^ m) (blockRate BUDGET_SIGN ^ retry m) value2752 ↔
      m ≤ n := by
  obtain ⟨hq, hn, hr, hr', pos, issue, pass, fail⟩ := ok
  have pass' := (Rat.cast_le (K := ℝ)).mpr pass
  have fail' := (Rat.cast_lt (K := ℝ)).mpr fail
  rw [cast_test, Rat.cast_mul, Rat.cast_one] at pass' fail'
  have q0 := (Rat.cast_nonneg (K := ℝ)).mpr hq
  have z := blockRate_one BUDGET_SIGN
  have v : 1 ≤ value2752 := one_le_pow₀ z
  have m0 := mul_nonneg q0 (pow_nonneg (zero_le_one.trans z) m)
  have v₀ := zero_lt_one.trans_le v
  have bounds := sandwich (show room < 2^22 by decide)
  constructor
  · intro fit
    by_contra! lt
    have x := (sandwich hn).1.trans (pow_le_pow_right₀ z (show n+1 ≤ m from lt))
    have y := (sandwich hr').1.trans (pow_le_pow_right₀ z (mono lt))
    exact (not_lt_of_ge ((step_iff _ _).mpr fit.step))
      (fail'.trans_le (test_mono rates.1 (mul_le_mul_of_nonneg_left x q0) y bounds.2 m0 v₀))
  · intro le
    have x := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ z le).trans (sandwich (show n < 2^22 by omega)).2) q0
    have y := (pow_le_pow_right₀ z (mono le)).trans (sandwich hr).2
    have im := (Rat.cast_le (K := ℝ)).mpr issue
    rw [Rat.cast_mul] at im
    have iv := (x.trans im).trans bounds.1
    exact ⟨v, iv.trans (le_mul_of_one_le_left v₀.le z),
      iv.trans (le_mul_of_one_le_left v₀.le (one_le_pow₀ z)),
      (step_iff _ _).mp ((test_mono rates.2 x y bounds.1 (m0.trans x)
        (Rat.cast_pos.mpr pos)).trans pass')⟩

/-- Use the same price cap for a retry and an issue. -/
theorem equal_iff (n : Nat) :
    Fits (blockRate BUDGET_SIGN ^ n) (blockRate BUDGET_SIGN ^ n) value2752 ↔
      n ≤ 3127756 := by
  simpa using limit 1 id monotone_id _ checked.1 n

/-- An illustrative lower retry price leaves more room for the issue. -/
theorem split_iff (n : Nat) :
    Fits (blockRate BUDGET_SIGN ^ n) (blockRate BUDGET_SIGN ^ 2500000) value2752 ↔
      n ≤ 3190991 := by
  simpa using limit 1 (fun _ => 2500000) monotone_const _ checked.2.1 n

/-- Charge the four strict SR multipliers on the issue. This uses a
joint price bound on issued draws. Individual unconditional scan bounds
do not justify multiplying conditional prices. -/
theorem strict_iff (n : Nat) :
    Fits ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ n)
      (blockRate BUDGET_SIGN ^ 2500000) value2752 ↔ n ≤ 2949350 :=
  limit strictOffers (fun _ => 2500000) monotone_const _ checked.2.2 n

#print axioms equal_iff
#print axioms split_iff
#print axioms strict_iff
end
end Alias29.SignRetry.PaidLoop.Allowance
