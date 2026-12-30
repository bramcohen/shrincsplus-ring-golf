import HT3LiveRightScanLayout
import HT3LaunchSibling2752

/-! Statement and proofs; built by the lead before landing.

A right entry state with a zero mode register runs the twin scan over zero earlier entries in four steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.empty_steps {m : Mode} {s u : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) (mode : u.getReg .x7 = 0) :
    ∃ x, Steps m.image u 4 4 x ∧ TopTwins.Exit u x 0 (seek m + 0x238) := by
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  exact empty_twins e.scan_layout twins e.pc mode

#print axioms RightEntry.empty_steps
end Alias29.U2752.HT3.Launch
