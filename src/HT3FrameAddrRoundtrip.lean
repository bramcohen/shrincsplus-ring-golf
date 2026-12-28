import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

The address of every frame up to 824 fits in 32 bits, so truncating it to a word of 32 bits and
extending it back gives the same address. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem addr_roundtrip {j : Nat} (hj : j ≤ 824) :
    ((addr j).truncate 32).zeroExtend 64 = addr j := by
  apply BitVec.eq_of_toNat_eq
  have nat := addr_nat hj
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,nat,Nat.mod_eq_of_lt (by omega)]

#print axioms addr_roundtrip
end Alias29.U2752.HT3.Frames
