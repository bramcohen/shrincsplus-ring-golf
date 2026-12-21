import Uniform2754ChainLateProofDpRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

/-- A direct activation spends its debit now. A pair spends the next
state's carry. In either case the point estimate supplies the other factor. -/
theorem activation_cost {A B d e w c : ℚ} (na : 0 ≤ A) (nc : 0 ≤ c)
    (pd : 0 < d) (pe : 0 < e) (point : A / (d * e) ≤ B) (fee : w * d ≤ c) :
    A * w ≤ B * c * e := by
  apply le_of_mul_le_mul_right _ pd
  rw [mul_assoc A]
  refine (mul_le_mul_of_nonneg_left fee na).trans ?_
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos pd pe)).mp point) nc).trans_eq ?_
  ring

theorem direct_cost {A B d w c : ℚ} (na : 0 ≤ A) (nc : 0 ≤ c)
    (pd : 0 < d) (point : A / d ≤ B) (fee : w * d ≤ c) :
    A * w ≤ B * c := by
  simpa only [mul_one] using activation_cost na nc pd zero_lt_one (by simpa using point : A / (d*1) ≤ B) fee

theorem ordered_cost {A B e w c : ℚ} (na : 0 ≤ A) (nc : 0 ≤ c)
    (pe : 0 < e) (point : A / e ≤ B) (fee : w ≤ c) :
    A * w ≤ B * c * e :=
  activation_cost na nc zero_lt_one pe (by simpa using point) (by simpa using fee)

#print axioms direct_cost
#print axioms ordered_cost
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
