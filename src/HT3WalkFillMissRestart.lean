import Top2752ScanRoot
import SignLogTopBatchImage

/-! Statement and proofs; built by the lead before landing.

A root fill that missed restarts the batch dispatcher in four ordinary steps. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_miss_restart {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (false, y)) :
    ∃ w, Steps Alias29.U2752.SignerLog.image t 4 4 w ∧
      w.pc = TopBatch.seek (TopCombine.loc 0x5808 300) ∧ w.getReg .x4 = t.getReg .x28 ∧
      w.getReg .x7 = 1 ∧ RegsPreserved [.x4, .x7] t w ∧ w.mem = t.mem := by
  obtain ⟨tpc, -, -⟩ := h.miss rfl
  exact TopBatch.full Alias29.U2752.SignerLog.top_batch_image.batch (tpc.trans (full_pc 0x5808))
    h.ctx.mode

#print axioms fill_miss_restart
end Alias29.U2752.Top.Mem
