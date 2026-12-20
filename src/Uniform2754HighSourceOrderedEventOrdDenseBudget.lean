import Uniform2754HighSourceOrderedEventOrdDenseCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

set_option exponentiation.threshold 10000
abbrev kap (s : Bool) := if s then kapK16 else kapK10
abbrev decay : ℚ := 9979/10000

theorem rates (s : Bool) :
    1 ≤ rate s ∧ rate s ≤ 5.384 ∧ 0 < kap s ∧ rate s ≤ decay * kap s := by
  cases s <;> decide +kernel

def budget (s : Bool) (n r : ℕ) : ℚ := 6^r * kap s ^ n

theorem budget_pos (s : Bool) (n r : ℕ) : 0 < budget s n r :=
  mul_pos (by positivity) (pow_pos (rates s).2.2.1 _)

theorem price (s : Bool) (K R : Finset C) (hr : R.card ≤ 2)
    (n r t d : ℕ) (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    (ht : t ≤ K.card) (hd : d ≤ (starts (K ∪ R)).card) :
    P s K R ≤ (q^2049 * 5.384^2 * 0.9 * decay^t * disc^d) * budget s n r := by
  obtain ⟨hl,hu,hk,hk'⟩ := rates s
  have hp := pow_le_pow_right₀ hl hkr
  rw [pow_add] at hp
  have hn := pow_le_pow_left₀ (zero_le_one.trans hl) hk' n
  rw [mul_pow] at hn
  have ht' : t ≤ n+r := ht.trans hkr
  have hrr : rate s ≤ decay * (0.9 * 6) := hu.trans (by decide +kernel)
  have hrp := pow_le_pow_left₀ (zero_le_one.trans hl) hrr r
  rw [mul_pow, mul_pow] at hrp
  have hd1 : (0.9:ℚ)^r ≤ 0.9 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 0.9)
      (by norm_num) hr1
  have hq : 0 < q := by decide +kernel
  have hde : 0 < decay := by decide +kernel
  have hdi : 0 < disc := by decide +kernel
  have hh : 0 < rate s := lt_of_lt_of_le zero_lt_one hl
  have hrs : rate s^R.card ≤ (5.384:ℚ)^2 :=
    (pow_le_pow_right₀ hl hr).trans (pow_le_pow_left₀ hh.le hu _)
  have h1 : rate s^K.card ≤ decay^t * (kap s^n * (0.9 * 6^r)) := by
    refine hp.trans ((mul_le_mul hn hrp (by positivity) (by positivity)).trans ?_)
    rw [show decay ^ n * kap s ^ n * (decay ^ r * (0.9 ^ r * 6 ^ r)) =
      decay^(n+r) * (kap s^n * (0.9^r * 6^r)) by rw [pow_add]; ring]
    exact mul_le_mul (pow_le_pow_of_le_one hde.le (by decide +kernel) ht')
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd1 (by positivity))
        (by positivity)) (by positivity) (by positivity)
  rw [product_eq]
  have hd' := pow_le_pow_of_le_one hdi.le (by decide +kernel) hd
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q^2049))
    hrs (by positivity) (by positivity)) hd' (by positivity) (by positivity)).trans ?_
  unfold budget
  exact le_of_eq (by ring)

theorem q_bound : q^2049 * 5.384^2 * 0.9 ≤ 26.1 := by decide +kernel
theorem price291 : (26.1:ℚ) * decay^291 ≤ 14.5 := by decide +kernel
theorem price1000 : (26.1:ℚ) * decay^1000 ≤ 3.25 := by decide +kernel
theorem price2047 : (26.1:ℚ) * decay^2047 ≤ 0.36 := by decide +kernel


theorem pay (s : Bool) (K R : Finset C) (hr : R.card ≤ 2)
    (n r : ℕ) (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {t d : ℕ} {p f credit : ℚ} (ht : t ≤ K.card) (hd : d ≤ (starts (K ∪ R)).card)
    (hp : 26.1 * decay^t ≤ p) (hf : 0 ≤ f) (hc : f * (p * disc^d) ≤ credit) :
    f * P s K R ≤ credit * budget s n r := by
  have hde : 0 < decay := by decide +kernel
  have hdi : 0 < disc := by decide +kernel
  have h := (mul_le_mul_of_nonneg_right q_bound (pow_pos hde t).le).trans hp
  have hh := (price s K R hr n r t d hkr hr1 ht hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_pos hdi d).le)
      (budget_pos s n r).le)
  refine (mul_le_mul_of_nonneg_left hh hf).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (budget_pos s n r).le

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
