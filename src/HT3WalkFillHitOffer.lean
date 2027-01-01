import Top2752ScanRoot
import SignLogMatchedBlocks

/-! Statement and proofs; built by the lead before landing.

A root fill that hit a pair offers it in one ordinary step to the offer return. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_hit_offer {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y)) :
    Steps Alias29.U2752.SignerLog.image t 1 1 (t.setPC (0x5808 + 0x5c0)) := by
  obtain ⟨p, q', hq, tpc, t4, -⟩ := h.hit rfl
  exact root_offer Alias29.U2752.SignerLog.matched_blocks (tpc.trans (loc99 0x5808).symm)
    (t4.trans h.ctx.root.symm)

#print axioms fill_hit_offer
end Alias29.U2752.Top.Mem
