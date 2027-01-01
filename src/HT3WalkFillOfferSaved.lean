import Top2752ScanFirst

/-! Statement and proofs; built by the lead before landing.

The root fill offer keeps the saved signer return link across its PC-only
transition. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem fill_offer_saved {T : Leaves} {s t : MachineState} {y : Half}
    (sv : TopCall.Saved s 0x1010)
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y)) :
    TopCall.Saved (t.setPC (0x5808 + 0x5c0)) 0x1010 := by
  have wl := root_kids.wl
  have wr := root_kids.wr
  refine ⟨?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact (h.regs .x3 (by decide)).trans sv.ctrl
  · rw [MachineState.getMem_setPC]
    exact (h.mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame).trans sv.link

#print axioms fill_offer_saved
end Alias29.U2752.Top.Mem
