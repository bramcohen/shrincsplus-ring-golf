import TopCall2752
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The fifteen-word return window at 0x5808 plus 0x5c0 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_exit_code : CodeAt image (0x5808 + 0x5c0) TopCall.exitCode :=
  codeAt TopCall.signer.exit (by decide +kernel)

#print axioms top_exit_code
end Alias29.U2752.SignerLog
