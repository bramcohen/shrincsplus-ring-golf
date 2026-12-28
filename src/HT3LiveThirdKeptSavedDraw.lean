import HT3LiveThirdReturnSavedDraw
import HT3LiveThirdEntrySavedDraw

/-! Statement and proofs; built by the lead before landing.

The saved draw survives the third entry, the third return and a kept seek step. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.kept_saved_draw {m : Mode} {h : Hash} {s v u w y : MachineState} {j : Nat}
    (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) (kept : TopSeek.Kept w y)
    (d : SavedDraw v) : SavedDraw y :=
  (b.saved_draw (e.saved_draw d)).move fun q _ => congrFun kept.mem q

#print axioms ThirdReturn.kept_saved_draw
end Alias29.U2752.HT3.Launch
