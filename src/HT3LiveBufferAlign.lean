import HT3LiveBufferNat

/-! Statement and proofs; built by the lead before landing.

The triple buffer of a frame below 824 is aligned to eight bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem buf_align {j : Nat} (hj : j < 824) : (buf j).toNat % 8 = 0 := by
  rw [buf_nat hj]
  omega

#print axioms buf_align
end Alias29.U2752.HT3.Launch.Group
