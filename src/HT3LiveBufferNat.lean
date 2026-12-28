import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

The address of the triple buffer of a frame below 824, as a natural number, is the base address of the
buffers plus 72 times the number of its leaf. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem buf_nat {j : Nat} (hj : j < 824) : (buf j).toNat = 0x80000 + 72 * Frames.leafNo j := by
  exact bv_ofNat_toNat_of_lt (by unfold Frames.leafNo; split <;> omega)

#print axioms buf_nat
end Alias29.U2752.HT3.Launch.Group
