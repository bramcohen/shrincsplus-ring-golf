import SignLogTopEnterCode
import SignLogTopExitCode

/-! Statement and proofs; built by the lead before landing.

The shared HT3 call window at 0x5808 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem top_call_code : TopCall.Code image 0x5808 :=
  ⟨top_enter_code, top_exit_code⟩

#print axioms top_call_code
end Alias29.U2752.SignerLog
