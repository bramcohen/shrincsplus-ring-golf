import SignTopTokens
import TopHashReply

/-! Statement and proofs; built by the lead before landing.

Two words that hold the value formed from a hash answer, read back as a saved top child, form a node below the radix 131 * 2^120. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem child_lt_of_value (lo hi : Word) (a : BitVec 256)
    (value : lo.toNat + 2^64 * hi.toNat =
      a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120) :
    (Alias29.U2752.Signer.TopTokens.child lo hi).toNat < 131 * 2^120 := by
  have low : a.toNat % 2^120 < 2^120 := Nat.mod_lt _ (by positivity)
  have digit : (a.extractLsb' 128 64).toNat % 131 ≤ 130 := by
    have := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 131 by decide)
    omega
  have step : (a.extractLsb' 128 64).toNat % 131 * 2^120 ≤ 130 * 2^120 :=
    Nat.mul_le_mul_right _ digit
  unfold Alias29.U2752.Signer.TopTokens.child
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append, Nat.shiftLeft_eq]
  have comm : hi.toNat * 2^64 ||| lo.toNat = hi.toNat * 2^64 + lo.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt lo.isLt] 
  omega

#print axioms child_lt_of_value
end Alias29.U2752.HT3.Launch
