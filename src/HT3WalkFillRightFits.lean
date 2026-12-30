import Top2752ScanRoot

/-! Statement and proofs; built by the lead before landing.

The right slot read of a root fill hit is a valid aligned access. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_right_fits {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y)) :
    TopCall.Fits (t.getReg .x18) := by
  obtain ⟨p, q', hq, tpc, t4, t17, t18, p1, p2, -⟩ := h.hit rfl
  dsimp only at p1 p2
  obtain ⟨_, n⟩ := rep_node rootShapes.2 y.r h.right
  have c := cap_top rootShapes.2 root_kids.wr
  rw [root_kids.tr] at c
  have b := n.bound
  rw [t18]
  exact fits_slot (by decide) (by omega)

#print axioms fill_right_fits
end Alias29.U2752.Top.Mem
