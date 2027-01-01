import HT3WalkFillMissRestart

/-! Statement and proofs; built by the lead before landing.

A root fill that missed ends the root visit with a retry outcome after the four restart steps. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem fill_miss_retry {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (false, y)) :
    ∃ w, Steps Alias29.U2752.SignerLog.image t 4 4 w ∧ RootOut 0x5808 T s w (.retry y) := by
  obtain ⟨w, run, wpc, w4, w7, keepW, memW⟩ := fill_miss_restart h
  refine ⟨w, run, wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_, w4, keepW,
    getMem_of_mem memW⟩
  rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl

#print axioms fill_miss_retry
end Alias29.U2752.Top.Mem
