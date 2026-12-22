import Uniform2754OrderedGapEnvelopeFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


def envelope (b k x y : ℕ) (m : Masks.Mask) :=
  16 * (16*radix b)^k * (128*radix b)^(x+y) *
  (band x (m 0) (m 1) * band y (m 2) (m 3))

theorem point_le (b k x y : ℕ) (m : Masks.Mask)
    (C H L : ℕ) (A : Fin 4 → ℕ)
    (hC : C ≤ 16*radix b) (hH : H ≤ 128*radix b) (hL : L ≤ 128*radix b)
    (hA : ∀ i, 16*A i ≤ 2 * factor (m i) * (128*radix b)^jobs (m i)) :
    16^4 * (y.descFactorial (roleCount m true) * x.descFactorial (roleCount m false) *
      (C^k * (H^(y-roleCount m true) * L^(x-roleCount m false))) *
      (A 0 * (A 1 * (A 2 * A 3)))) ≤ envelope b k x y m := by
  by_cases hy : y < roleCount m true
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hy]
  by_cases hx : x < roleCount m false
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hx]
  let r := 128*radix b
  have d : r^(x+y) = r^(y-roleCount m true) * r^(x-roleCount m false) *
      (r^jobs (m 0) * (r^jobs (m 1) * (r^jobs (m 2) * r^jobs (m 3)))) := by
    simp only [←pow_add]
    apply congrArg (r ^ ·)
    have e : roleCount m true = jobs (m 2)+jobs (m 3) := rfl
    have f : roleCount m false = jobs (m 0)+jobs (m 1) := rfl
    omega
  let q := y.descFactorial (roleCount m true) * x.descFactorial (roleCount m false)
  calc
    _ = q * (C^k * (H^(y-roleCount m true) * L^(x-roleCount m false))) *
        (16*A 0 * (16*A 1 * (16*A 2 * (16*A 3)))) := by unfold q; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (le_refl q) (Nat.mul_le_mul
      (Nat.pow_le_pow_left hC _) (Nat.mul_le_mul (Nat.pow_le_pow_left hH _)
      (Nat.pow_le_pow_left hL _))))
      (Nat.mul_le_mul (hA 0) (Nat.mul_le_mul (hA 1) (Nat.mul_le_mul (hA 2) (hA 3))))
    _ = envelope b k x y m := by
      unfold r at d
      rw [envelope,d]
      simp only [band,q,show roleCount m true = jobs (m 2)+jobs (m 3) by rfl,
        show roleCount m false = jobs (m 0)+jobs (m 1) by rfl]
      ring

#print axioms point_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
