import HT3LiveBufferNat

/-! Statement and proofs; built by the lead before landing.

The address of the triple buffer of a frame below 824 survives truncation to 32 bits and extension. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem buf_roundtrip {j : Nat} (hj : j < 824) : ((buf j).truncate 32).zeroExtend 64 = buf j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt]
  rw [buf_nat hj]
  unfold Frames.leafNo
  split <;> omega

#print axioms buf_roundtrip
end Alias29.U2752.HT3.Launch.Group
