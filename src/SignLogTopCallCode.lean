import TopCall2752
import SignLogTransport2752
namespace Alias29.U2752.SignerLog
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_exit_code : CodeAt image (0x5808 + 0x5c0) TopCall.exitCode :=
  codeAt TopCall.signer.exit (by decide +kernel)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_enter_code : CodeAt image 0x5808 TopCall.enterCode :=
  codeAt TopCall.signer.enter (by decide +kernel)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem top_call_code : TopCall.Code image 0x5808 :=
  ⟨top_enter_code, top_exit_code⟩
end
end Alias29.U2752.SignerLog
