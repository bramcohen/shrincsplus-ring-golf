import HT3LiveThirdMode
import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

The third entry is followed by the four-step empty twin scan. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem ThirdEntry.empty_steps {m : Mode} {h : Hash} {s v u : MachineState}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) :
    ∃ x, Steps m.image u 4 4 x ∧ TopTwins.Exit u x 0 (seek m + 0x238) := by
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  exact empty_twins ready twins e.pc (ThirdEntry.zero_mode a e)

#print axioms ThirdEntry.empty_steps
end Alias29.U2752.HT3.Launch
