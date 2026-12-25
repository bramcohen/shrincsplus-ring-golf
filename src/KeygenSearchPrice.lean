import HonestCostTransfer
import Uniform2753ScreenRates

/-! Section 3.3. Check the integer search price at the real keygen
rate. A table supplies the lazy moment numerator at scale 2^64. One
further unit is reserved for exceptions. Only arithmetic is proved
about the earlier Alias29 row. Its underlying table is not imported. -/

namespace Alias29.U2752.Keygen.Search
open ShrincsGolf Alias29.Contest
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
set_option autoImplicit false
noncomputable section

def Fits (n r : Nat) : Prop :=
  (r : ℝ) / 2^64 + 1/2^64 ≤ blockRate BUDGET_KEYGEN ^ n

private def check (n t : Nat) : Prop :=
  16*n ≤ BUDGET_KEYGEN ∧
  powUpper (((t : ℚ) + 1) / 2^64) 19 BUDGET_KEYGEN ≤ 2^(16*n) ∧
  powUpper (2^65 / ((t : ℚ) + 2)) 19 BUDGET_KEYGEN < 2^(BUDGET_KEYGEN - 16*n)

private instance (n t : Nat) : Decidable (check n t) := by unfold check; infer_instance

private theorem power (n : Nat) :
    (blockRate BUDGET_KEYGEN ^ n) ^ BUDGET_KEYGEN = (2 : ℝ)^(16*n) := by
  have eq : blockRate BUDGET_KEYGEN ^ BUDGET_KEYGEN = (2 : ℝ)^16 := by
    rw [blockRate, ← Real.rpow_mul_natCast (by norm_num),
      div_mul_cancel₀ _ (by norm_num [BUDGET_KEYGEN])]
    norm_num
  rw [← pow_mul, mul_comm, pow_mul, eq, pow_mul]

/-- Raise to the budget power to eliminate the real root. For the
upper endpoint, round a scaled reciprocal upwards. Both computations
then stay above one despite the large exponents. -/
private theorem precise {n t : Nat} (h : check n t) (r : Nat) :
    Fits n r ↔ r ≤ t := by
  obtain ⟨le, a, b⟩ := h
  have size : BUDGET_KEYGEN < 2^19 := by decide
  have l := (Rat.cast_le (K := ℝ)).mpr
    ((pow_le_upper _ (by positivity) _ _ size).trans a)
  have u := (Rat.cast_lt (K := ℝ)).mpr
    ((pow_le_upper _ (by positivity) _ _ size).trans_lt b)
  push_cast at l u
  have pos := pow_pos (zero_lt_one.trans_le (blockRate_one BUDGET_KEYGEN)) n
  have ne : BUDGET_KEYGEN ≠ 0 := by decide
  have lo : ((t : ℝ)+1) / 2^64 ≤ blockRate BUDGET_KEYGEN ^ n :=
    (pow_le_pow_iff_left₀ (by positivity) pos.le ne).mp (l.trans_eq (power n).symm)
  have hi : 2^65 / ((t : ℝ)+2) * blockRate BUDGET_KEYGEN ^ n < 2 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) ne, mul_pow, power]
    refine (mul_lt_mul_of_pos_right u (by positivity : (0:ℝ) < 2^(16*n))).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel le]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hi
  constructor
  · intro hr
    by_contra! lt
    have next : (t : ℝ)+1 ≤ r := by exact_mod_cast lt
    unfold Fits at hr
    linarith only [hi, next, hr]
  · intro hr
    rw [Fits, ← add_div]
    exact (div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _) (by positivity)).trans lo

set_option exponentiation.threshold 500000 in
private theorem endpoints :
    check 12920 26506749200066146656 ∧ check 12921 26507492941270709271 ∧
    check 14107 27404423184749043828 ∧ check 14108 27405192113392685956 ∧
    check 14125 27418267201808258587 := by decide +kernel

/-- The numerator in `SearchCost.T7.certified` from Alias29Fees. -/
def earlier := 26506828250875212235

theorem old_iff (n : Nat) : Fits n earlier ↔ 12921 ≤ n := by
  have yes := (precise endpoints.2.1 earlier).mpr (by decide)
  have no : ¬ Fits 12920 earlier := mt (precise endpoints.1 earlier).mp (by decide)
  refine ⟨fun h => ?_, fun h => yes.trans (pow_le_pow_right₀ (blockRate_one _) h)⟩
  by_contra! lt
  exact no (h.trans (pow_le_pow_right₀ (blockRate_one _) (by omega)))

theorem at_limit (r : Nat) : Fits 14125 r ↔ r ≤ 27418267201808258587 :=
  precise endpoints.2.2.2.2 r

theorem with_seventeen (r : Nat) : Fits 14108 r ↔ r ≤ 27405192113392685956 :=
  precise endpoints.2.2.2.1 r

theorem only_seventeen (r : Nat) :
    Fits 14108 r ∧ ¬ Fits 14107 r ↔
      27404423184749043829 ≤ r ∧ r ≤ 27405192113392685956 := by
  rw [with_seventeen, precise endpoints.2.2.1]
  omega

#print axioms old_iff
#print axioms at_limit
#print axioms only_seventeen
end
end Alias29.U2752.Keygen.Search
