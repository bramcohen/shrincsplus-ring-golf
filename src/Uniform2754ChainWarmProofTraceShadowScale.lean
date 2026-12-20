import Uniform2754ChainWarmProofTraceShadowPlane
import Uniform2754ChainWarmProofTraceShadowShift

namespace WarmCore.Intake.Shadow.AgePoly
open Finset

theorem coeff_scale {a : ℕ} (ha : 0 < a) (b c C d h t l : ℕ) (hl : l ≤ d) :
    (coeff a b c C d h t l : ℚ) / (a : ℚ)^(c+d) =
      ((C.choose h * 4^h * ((c-C).choose t * 2^t) : ℕ) : ℚ) *
        d.choose l * ((b : ℚ)/a)^l := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold coeff
  rw [show c+d = c+(d-l)+l by omega, pow_add _ (c+(d-l)), div_pow]
  push_cast
  field_simp

private theorem pick {a : ℕ} (ha : 0 < a) (b c C d h t r : ℕ) :
    ((∑ l ∈ range (d+1), if h+t+l = r then coeff a b c C d h t l else 0 : ℕ) : ℚ) /
      (a : ℚ)^(c+d) = headEntry c C h t ((b : ℚ)/a) d r := by
  by_cases ht : h+t ≤ r
  · have eq (l : ℕ) : h+t+l = r ↔ l = r-(h+t) := by omega
    simp only [eq, sum_ite_eq', mem_range, headEntry, if_pos ht]
    split
    · exact coeff_scale ha _ _ _ _ _ _ _ (by omega)
    · rw [Nat.choose_eq_zero_of_lt (show d < r-(h+t) by omega)]
      simp
  · have eq (l : ℕ) : h+t+l ≠ r := by omega
    simp [eq, headEntry, ht]

theorem lane_scale {a : ℕ} (ha : 0 < a) (b c C d r : ℕ) :
    (lane a b c C d r : ℚ) / (a : ℚ)^(c+d) = headLane c C ((b : ℚ)/a) d r := by
  unfold lane headLane
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro h _
  rw [Nat.cast_sum, sum_div]
  exact sum_congr rfl fun t _ => pick ha _ _ _ _ _ _ _

variable {σ : Type}

def denseLane (src : ℕ → ℕ → σ) (A : σ → ℕ → ℕ) (a b D r : ℕ) :=
  ∑ c ∈ range (min D 9+1), ∑ C ∈ range (min c 1+1),
    A (src c C) (D-c) * lane a b c C (D-c) r

theorem dense_scale (src : ℕ → ℕ → σ) (A : σ → ℕ → ℕ) {a : ℕ} (ha : 0 < a)
    (b D r : ℕ) (S : ℚ) :
    (denseLane src A a b D r : ℚ) / (a : ℚ)^D / S =
      denseHead src ((b : ℚ)/a) (fun x d => (A x d : ℚ)/S) D r := by
  unfold denseLane denseHead
  simp only [Nat.cast_sum, Nat.cast_mul, sum_div]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro C _
  simp only [mem_range] at hc
  rw [← lane_scale ha, Nat.add_sub_of_le (show c ≤ D by omega)]
  ring

#print axioms dense_scale
end WarmCore.Intake.Shadow.AgePoly
