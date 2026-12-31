import HT3WalkSlotInList
import Top2752ScanRoot

/-! Statement and proofs; built by the lead before landing.

After a successful root fill the left pointer register is a whole record of frame 2's current list. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem picked_left_inList {base : Word} {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut base T 1 rootShapes.1 rootShapes.2 false s t (true, y)) :
    Alias29.U2752.SignerLog.HT3Walk.InList t 2 (t.getReg .x17) := by
  obtain ⟨p, q', -, -, -, x17, -, hl, -, -⟩ := h.hit rfl
  obtain ⟨lr, node⟩ := rep_node _ _ h.left
  have top := root_kids.tl
  rw [top] at node
  rw [x17]
  exact Alias29.U2752.SignerLog.HT3Walk.slot_inList node hl

#print axioms picked_left_inList
end Alias29.U2752.Top.Mem
