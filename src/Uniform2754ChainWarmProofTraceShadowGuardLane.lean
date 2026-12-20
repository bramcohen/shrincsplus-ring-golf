import Uniform2754ChainWarmProofTraceShadowLane

namespace WarmCore.Intake.Shadow.Lane
open Finset

def total (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i

/-- Append the sum as a high digit. The aggregate high digit bounds
the mass of every lower digit even before carries have been excluded. -/
def guarded (B n : ℕ) (f : ℕ → ℕ) :=
  (∑ i ∈ range n, f i * B^i) + total n f * B^n

theorem guard_lane {B n j : ℕ} (hB : 0 < B) (hj : j < n) (f : ℕ → ℕ) :
    Lane B j (guarded B n f) (f j) (total n f) := by
  have g : Lane B j (total n f * B^n) 0 0 := by
    refine ⟨le_rfl, 0, by simp, ?_⟩
    simp only [mul_zero, add_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B hj) _)
  have h := Lane.sum (B := B) (m := j) (range n)
    (fun i => f i * B^i) (fun i => if i = j then f i else 0) f
    (fun i _ => monomial hB j i (f i))
  rw [sum_ite_eq', if_pos (mem_range.mpr hj)] at h
  simpa only [add_zero, guarded, total] using h.add g

theorem guard_le (B n : ℕ) (f : ℕ → ℕ) : total n f * B^n ≤ guarded B n f :=
  Nat.le_add_left _ _

theorem guarded_read {B n j z c w : ℕ} (hB : 0 < B) (h : Lane B j z c w)
    (mass : w * B^n ≤ z) (test : z / B^n < B) : z / B^j % B = c :=
  h.read (lt_of_le_of_lt ((Nat.le_div_iff_mul_le (Nat.pow_pos hB)).mpr mass) test)

#print axioms guard_lane
#print axioms guarded_read
end WarmCore.Intake.Shadow.Lane
