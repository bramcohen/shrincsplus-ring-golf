import TopCall2752
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The thirteen-word startup and packet setup window at 0x5808 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_enter_code : CodeAt image 0x5808 TopCall.enterCode :=
  codeAt TopCall.signer.enter (by decide +kernel)

#print axioms top_enter_code
end Alias29.U2752.SignerLog
