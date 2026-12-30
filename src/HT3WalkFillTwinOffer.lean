import Top2752ScanVisit
import SignLogTopCallCode

/-! Statement and proofs; built by the lead before landing.

A root fill with a twinned child offers it and runs the two ordinary steps to the restart window. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_twin_offer {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y))
    (tw : (y.l.twins || y.r.twins) = true) :
    Steps Alias29.U2752.SignerLog.image (t.setPC (0x5808 + 0x5c0)) 2 2
      ((t.setPC (0x5808 + 0x5c0)).setPC (0x5808 + 0x4b4)) := by
  set u := t.setPC (0x5808 + 0x5c0) with hu
  have x26 : u.getReg .x26 = 1 := by
    rw [hu, MachineState.getReg_setPC, h.twins, tw]; rfl
  have x7 : u.getReg .x7 = 0 := by rw [hu, MachineState.getReg_setPC]; exact h.ctx.mode
  have oc : TopCall.offerCost u = 2 := by unfold TopCall.offerCost; rw [if_pos x7]
  have op : TopCall.offerPC 0x5808 u = 0x5808 + 0x4b4 := by
    unfold TopCall.offerPC; rw [if_pos ⟨x7, by rw [x26]; decide⟩]
  have run := Alias29.U2752.SignerLog.top_call_code.offer (s := u) rfl
  rw [oc, op] at run
  exact run

#print axioms fill_twin_offer
end Alias29.U2752.Top.Mem
