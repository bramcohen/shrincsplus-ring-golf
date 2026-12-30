import HT3Launch2752

/-! Statement and proofs; built by the lead before landing.

The label stored for a hash answer, the low 120 bits plus the next 64 bits modulo 131 shifted up by 120 bits, is below the radix 131 * 2^120. -/
namespace Alias29.U2752.HT3.Launch
set_option autoImplicit false

theorem label_lt (a : BitVec 256) :
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120 < 131 * 2^120 := by
  have lo : a.toNat % 2^120 < 2^120 := Nat.mod_lt _ (by positivity)
  have hi : (a.extractLsb' 128 64).toNat % 131 ≤ 130 := by
    have := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 131 by decide)
    omega
  have step : (a.extractLsb' 128 64).toNat % 131 * 2^120 ≤ 130 * 2^120 :=
    Nat.mul_le_mul_right _ hi
  omega

#print axioms label_lt
end Alias29.U2752.HT3.Launch
