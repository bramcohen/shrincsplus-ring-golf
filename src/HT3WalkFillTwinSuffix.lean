import HT3WalkFillTwinRestart

/-! Statement and proofs; built by the lead before landing.

A root fill that ends without a hit and without an outside twin restarts into
the first recovery seek, retaining the root contract of a retry. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem fill_twin_suffix {T : Leaves} {s t : MachineState} {y : Bool × Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t y) :
    ∃ w, Steps Alias29.U2752.SignerLog.image
        ((t.setPC (0x5808 + 0x5c0)).setPC (0x5808 + 0x4b4)) 3 3 w ∧
      RootOut 0x5808 T s w (.retry y.2) := by
  obtain ⟨w, run, wpc, w4, w7, keep, mem⟩ := fill_twin_restart t
  refine ⟨w, run, wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_, w4, keep,
    fun p => getMem_of_mem mem p⟩
  simpa using h.twins

#print axioms fill_twin_suffix
end Alias29.U2752.Top.Mem
