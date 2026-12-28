import HT3LiveBufferNat

/-! Statement and proofs; built by the lead before landing.

The triple buffer of a frame below 824 lies at or above the base address of the buffers. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem buf_low {j : Nat} (hj : j < 824) : 0x80000 ≤ (buf j).toNat := by
  rw [buf_nat hj]
  exact Nat.le_add_right _ _

#print axioms buf_low
end Alias29.U2752.HT3.Launch.Group
