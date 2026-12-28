import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

An installed frame of index at least 2 and below 412 is not the root frame whose address is held in
register 6. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u : MachineState}

theorem live_row_nonroot {j : Nat} (h2 : 2 ≤ j) (hj : j < 412) (root : u.getReg .x6 = 0x92040) :
    Frames.addr j ≠ u.getReg .x6 := by
  rw [root]
  have e := Frames.addr_nat (j := j) (by omega)
  intro eq
  have t := congrArg BitVec.toNat eq
  change _ = 0x92040 at t
  omega

#print axioms live_row_nonroot
end Alias29.U2752.HT3.Launch.Group
