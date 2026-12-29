import HT3Descent2752
import SignLogTopSeekCode

/-! Statement and proofs; built by the lead before landing.

In the failure-log signer image the frame installation reaches the first tip at 0x5b40 in 163 steps. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem first_tip {s t : MachineState} (e : HT3.Frames.Exit 0x583c s t) :
    ∃ v, Steps image t 163 163 v ∧ v.pc = 0x5b40 ∧ v.getReg .x4 = HT3.Frames.addr 512 ∧
      TopSeek.Kept t v :=
  HT3.Frames.firstTip top_seek_code e rfl

#print axioms first_tip
end Alias29.U2752.SignerLog
