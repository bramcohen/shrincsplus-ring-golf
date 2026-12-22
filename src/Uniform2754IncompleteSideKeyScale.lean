import Uniform2754IncompleteSideCertificate
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Tactic.Positivity

namespace Uniform2754.SideEval.Key
variable {m L h c : ℕ} (a : Key m L h c)

def rate : ℚ≥0 := a.price / 1000
def scalar : ℚ≥0 := a.amount / ((2:ℚ≥0)^a.bits)^2

theorem rate_pos : 0 < a.rate := by
  unfold rate
  have := a.positive
  positivity

theorem rate_eq : (a.rate : ℚ) = (a.price:ℚ)/1000 := by
  simp [rate]

include a in
theorem width_le : (L:ℤ)*2^h ≤ 2048 := by
  exact_mod_cast a.width

theorem scalar_le :
    (block m L h c a.price (2^a.bits) 0 (2049-L) : ℚ) ≤
      (a.scalar : ℚ) * ((2^a.bits : ℕ):ℚ)^2 := by
  have hq : (block m L h c a.price (2^a.bits) 0 (2049-L) : ℚ) ≤ a.amount := by
    exact_mod_cast a.bound
  refine le_trans hq ?_
  simp [scalar,div_mul_cancel₀ _ (by positivity : ((2:ℚ)^a.bits)^2 ≠ 0)]

#print axioms rate_pos
#print axioms rate_eq
#print axioms width_le
#print axioms scalar_le
end Uniform2754.SideEval.Key
