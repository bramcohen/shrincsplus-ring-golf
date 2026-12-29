import RetainTariff2752

namespace RetainPacked2752.Products
set_option autoImplicit false
set_option exponentiation.threshold 65536
theorem ceil_le (x d k : Nat) (hd : 0 < d) :
    (x+d-1)/d ≤ k ↔ x ≤ k*d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem ceil_scale (x d c : Nat) (hd : 0 < d) (hc : 0 < c) :
    (x*c+d*c-1)/(d*c) = (x+d-1)/d := by
  have iff (k : Nat) : (x*c+d*c-1)/(d*c) ≤ k ↔ (x+d-1)/d ≤ k := by
    rw [ceil_le _ _ _ (Nat.mul_pos hd hc), ceil_le _ _ _ hd, ← Nat.mul_assoc,
      Nat.mul_le_mul_right_iff hc]
  exact Nat.le_antisymm ((iff _).mpr (Nat.le_refl _)) ((iff _).mp (Nat.le_refl _))

theorem denominator (q M : Nat) :
    2^500 * (1024*2^32)^(2*q) * (M * 256^0) * 2048^(4*q) =
      2^(500+95*q) * M * 2048^(3*q) := by
  rw [Nat.pow_zero, Nat.mul_one, show (1024*2^32 : Nat) = 2^42 by decide,
    show (2048 : Nat) = 2^11 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_right_comm _ M, Nat.mul_right_comm (2^(500+95*q)) M,
    ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [show 500+42*(2*q)+11*(4*q) = 500+95*q+11*(3*q) by omega]

theorem tariffCeil_eq (q D n : Nat) :
    (fact D * 2048^(3*q) * n * (1000000*2^320) + feeDivisor q - 1) / feeDivisor q =
      tariffCeil q D n := by
  rw [feeDivisor, denominator,
    show fact D * 2048^(3*q) * n * (1000000*2^320) =
      1000000*2^320 * fact D * n * 2048^(3*q) by ac_rfl]
  exact ceil_scale _ _ _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

end RetainPacked2752.Products
