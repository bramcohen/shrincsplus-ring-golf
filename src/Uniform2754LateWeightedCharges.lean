import Uniform2754HighEndpointMomentBill
import Uniform2754LateWeightedAudit

/-! The weighted tariff acts directly on an arbitrary mass. No array
of rounded profile numerators is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill

variable {I : Type} (S : Finset I) (d f : I → ℕ) (k : Fin 3) (n j : ℕ)
    (fee : ℚ) (cost : I → ℚ)

def linearCharge (p : Profile) :=
  fee * ∑ i ∈ S, (f i : ℚ) * (elem p.recent p.high p.mid n (d i) : ℚ)

theorem charge_eq (mass : Profile → ℚ)
    (coeff : ∀ i ∈ S, cost i * 2 * (degreeScale k.val (j+1) / 2048)^(d i) *
      ((d i).factorial:ℚ) = fee * f i) :
    ∑ i ∈ S, cost i * total (grid n) mass k n j (d i) =
      ∑ p ∈ grid n, linearCharge S d f n fee p * mass p := by
  simp only [total, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  rintro ⟨a,h,z⟩ _
  rw [linearCharge,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [Profile.quote,coeff_eq,column_coeff,Nat.cast_mul]
  have e := coeff i hi
  rw [div_pow] at e
  rw [←mul_assoc fee,←e]
  ring

theorem charge_value (D : Audit) (deg : ∀ i ∈ S, d i ≤ n)
    (small : (∑ i ∈ S, f i) * 9^n < D.base)
    (pack : D.packed = reversePoly S d f D.base n) (p : Profile) :
    linearCharge S d f n fee p = fee * (D.value n p.recent p.high p.mid : ℚ) := by
  rw [Audit.value,pack,reverse_read S d f _ _ _ _ _ deg small]
  simp only [linearCharge,Nat.cast_sum,Nat.cast_mul]

#print axioms charge_eq
#print axioms charge_value
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
