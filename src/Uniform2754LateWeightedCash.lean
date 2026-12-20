import Uniform2754LateWeightedAudit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

namespace Uniform2754.EndColumn.Audit
variable (D : Audit)

theorem rational {n a h z : ℕ} (ck : D.check n) (ha : a ≤ n) (hh : h < 4) (hz : z < 2)
    (ok : h+z ≤ a) (pos : 0 < D.rhs) :
    (D.lhs : ℚ) * D.value n a h z / D.rhs ≤
      ((D.u:ℚ)/4096)^a * ((D.v:ℚ)/4096)^h * ((D.w:ℚ)/4096)^z := by
  have p : (0 : ℚ) < D.rhs := by exact_mod_cast pos
  have b := D.bound ck ha hh hz ok
  rw [pow_add,pow_add] at b
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
    div_le_div_iff₀ p (by positivity),mul_comm _ (D.rhs : ℚ)]
  simp only [mul_assoc] at b ⊢
  exact_mod_cast b

theorem pay {x : ℚ} {u t : ℕ} (hu : 0 < u) (hr : 0 < D.rhs)
    (fit : x * (u:ℚ) * D.rhs ≤ (t:ℚ) * 2^256 * D.lhs)
    (v : ℕ) :
    x * v ≤ (t:ℚ) * 2^256 / u * (D.lhs * (v:ℚ) / D.rhs) := by
  have h := mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg (α:=ℚ) v)
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

#print axioms rational
#print axioms pay
end Uniform2754.EndColumn.Audit
