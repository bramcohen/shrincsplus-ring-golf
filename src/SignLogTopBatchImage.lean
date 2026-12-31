import SignLogTopBatchCode
import SignLogTopCombineCode
import TopBatchSearch2752

/-! Statement and proofs; built by the lead before landing.

The HT3 batch and combine windows at 0x5808 are unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem top_batch_image : TopBatch.BatchImage image 0x5808 :=
  ⟨by rw [show TopCombine.loc 0x5808 300 = 0x5cb8 by decide +kernel]; exact top_batch_code,
    top_combine_code⟩

#print axioms top_batch_image
end Alias29.U2752.SignerLog
