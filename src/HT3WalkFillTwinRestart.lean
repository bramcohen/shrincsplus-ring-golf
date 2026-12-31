import Top2752ScanRoot
import SignLogTopBatchImage

/-! Statement and proofs; built by the lead before landing.

After the twin offer the restart window runs three ordinary steps back to the seek. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem fill_twin_restart (t : MachineState) :
    ∃ w, Steps Alias29.U2752.SignerLog.image
        ((t.setPC (0x5808 + 0x5c0)).setPC (0x5808 + 0x4b4)) 3 3 w ∧
      w.pc = TopBatch.seek (TopCombine.loc 0x5808 300) ∧ w.getReg .x4 = t.getReg .x28 ∧
      w.getReg .x7 = 1 ∧ RegsPreserved [.x4, .x7] t w ∧ w.mem = t.mem := by
  obtain ⟨w, run, wpc, w4, w7, keep, mem⟩ :=
    TopBatch.restart Alias29.U2752.SignerLog.top_batch_image.batch
      (s := (t.setPC (0x5808 + 0x5c0)).setPC (0x5808 + 0x4b4)) (batch_pc 0x5808)
  refine ⟨w, run, wpc, ?_, w7, fun r hr => ?_, mem⟩
  · rw [w4, MachineState.getReg_setPC, MachineState.getReg_setPC]
  · rw [keep r hr, MachineState.getReg_setPC, MachineState.getReg_setPC]

#print axioms fill_twin_restart
end Alias29.U2752.Top.Mem
