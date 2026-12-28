import HT3LaunchBranchFields2752
import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

The installed frame 32 is never the reference frame in the base register at a live heap, whatever the
history of writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s v : MachineState} {w : List Word}

theorem miss32_nonroot (fields : BranchFields s) (live : LiveHeap s v w) :
    Frames.addr 32 ≠ v.getReg .x6 := by
  rw [live.regs .x6 (by decide),fields.ref]
  decide

#print axioms miss32_nonroot
end Alias29.U2752.HT3.Launch.Group
