import HT3FrameRows2752
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The 128 instructions that install the HT3 heap, at 0x583c, are unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_frames_code : CodeAt image 0x583c HT3.Frames.code :=
  codeAt HT3.Frames.signer_at (by decide +kernel)

#print axioms top_frames_code
end Alias29.U2752.SignerLog
