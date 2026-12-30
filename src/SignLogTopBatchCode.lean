import TopBatchCode2752
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The HT3 batch window at 0x5cb8 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_batch_code : CodeAt image 0x5cb8 TopBatch.code :=
  codeAt TopBatch.signer_at (by decide +kernel)

#print axioms top_batch_code
end Alias29.U2752.SignerLog
