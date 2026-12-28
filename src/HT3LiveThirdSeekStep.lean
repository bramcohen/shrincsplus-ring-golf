import HT3LaunchThird2752
import HT3LaunchBranchFields2752

/-! Statement and proofs; built by the lead before landing.

The third seek state has the step word of frame 257 at zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdSeek.step257 {m : Mode} {h : Hash} {s v : MachineState} (a : ThirdSeek m h s v)
    (fields : BranchFields s) : TopSeek.word v (Frames.addr 257) 24 = 0 := by
  have same : TopSeek.word v (Frames.addr 257) 24 = TopSeek.word s (Frames.addr 257) 24 := by
    unfold TopSeek.word
    rw [a.keep _ (by unfold thirdSafe; decide)]
  rw [same]
  exact fields.step257

#print axioms ThirdSeek.step257
end Alias29.U2752.HT3.Launch
