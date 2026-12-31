import HT3WalkFillHitOffer
import HT3WalkFillTwinOffer

/-! Statement and proofs; built by the lead before landing.

A twinned root hit runs three ordinary steps from the fill to the restart window. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_twin_prefix {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y))
    (tw : (y.l.twins || y.r.twins) = true) :
    Steps Alias29.U2752.SignerLog.image t 3 3
      ((t.setPC (0x5808 + 0x5c0)).setPC (0x5808 + 0x4b4)) :=
  (fill_hit_offer h).trans (fill_twin_offer h tw)

#print axioms fill_twin_prefix
end Alias29.U2752.Top.Mem
