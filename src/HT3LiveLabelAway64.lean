import TopSeekPartner
import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

A state that agrees with another away from the step word of frame 64 has the same label at 0x4bbcb8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem label_away64 {x y : MachineState}
    (keep : ∀ q, q ≠ Frames.addr 64 + 24 → y.getMem q = x.getMem q) :
    TopSeek.label y 0x4bbcb8 = TopSeek.label x 0x4bbcb8 := by
  have eq : y.getMem 0x4bbcd0 = x.getMem 0x4bbcd0 := keep 0x4bbcd0 (by decide +kernel)
  have ey : TopSeek.label y 0x4bbcb8 = (extractWord32 (y.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have ex : TopSeek.label x 0x4bbcb8 = (extractWord32 (x.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [ey, ex, eq]

#print axioms label_away64
end Alias29.U2752.HT3.Launch
