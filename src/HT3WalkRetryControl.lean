import HT3WalkRetryFrame
import Top2752ScanTipEnd
import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

After a retry the machine sits at the join loop head in the top frame in join mode. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr)
set_option autoImplicit false

theorem retry_control {T : Leaves} {s t u : MachineState} {x : Half}
    (exit : Alias29.U2752.HT3.Frames.Exit 0x583c u s)
    (h : RootOut 0x5808 T s t (.retry x)) :
    t.pc = TopCombine.loc 0x5808 141 ∧ t.getReg .x4 = addr 823 ∧ t.getReg .x7 = 1 := by
  refine ⟨?_, retry_frame h (exit.last.trans (by decide)), h.2.1⟩
  rw [h.1]
  exact seek_pc 0x5808

#print axioms retry_control
end Alias29.U2752.Top.Mem
