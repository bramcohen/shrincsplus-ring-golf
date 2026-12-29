import SignLogTopCallCode
import SignLogTopFramesCode
import HT3BeforeStatic2752

/-! Statement and proofs; built by the lead before landing.

After the control area call returns to 0x5818 the nine port steps and the frame installer run in the failure-log signer image and leave the installed state at 0x583c. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem top_install {s : MachineState} {ra : Word} (pc : s.pc = 0x5818)
    (link : s.getMem 0xb2000 = ra) :
    ∃ t u k c, Steps image s 9 9 t ∧ TopCall.Ports 0x5808 s t ∧
      Steps image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧ HT3.Frames.Exit 0x583c t u ∧
      HT3.Before.Initial u ra := by
  have e : (0x5808 : Word) + 0x34 = 0x583c := by decide
  have frames : CodeAt image (0x5808 + 0x34) HT3.Frames.code := by
    rw [e]; exact top_frames_code
  have := HT3.Before.install top_call_code frames (pc.trans (by decide)) link
  rw [e] at this
  exact this

#print axioms top_install
end Alias29.U2752.SignerLog
