import Uniform2754ChainRepairGapOriginCount
import Alias29ContactsPairSignedCode

/-! One signed integer per prefix length and initial load. The same
integer works at every width and every supported cardinality. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}


def originSum (c k : ℕ) : ℤ :=
  ∑ a : Fin (radix 0), ∑ z : Masks.Mask,
    orientInt (fixedMask c ∅) z * (rootNumerator c a z : ℤ)^k

def originDen (k : ℕ) : ℕ := (16 * radix 0)^k * radix 0

theorem prefixPower_zero (u n c k : ℕ) :
    prefixPower u n 0 c k = (originSum c k : ℚ) / originDen k := by
  unfold prefixPower avg
  simp only [Fin.val_zero, Fintype.card_fin, originSum, originDen, Int.cast_sum, Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,intEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have splitDen (a b d : ℚ) : a / (b*d) = a / b / d := by ring
  conv_rhs => rw [splitDen]
  apply congrArg (· / _)
  simp only [sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  rw [freePower_zero,div_pow,←mul_div_assoc]

#print axioms prefixPower_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
