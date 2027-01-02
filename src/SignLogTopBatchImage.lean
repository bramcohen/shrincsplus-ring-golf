import TopCombineCode
import SignLogTransport2752
import TopBatchCode2752
import TopBatchSearch2752
namespace Alias29.U2752.SignerLog
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_combine_code : TopCombine.Code image 0x5808 :=
  show CodeAt image (TopCombine.loc 0x5808 318) TopCombine.code from
    codeAt (show CodeAt Signer.image (TopCombine.loc 0x5808 318) TopCombine.code from
      TopCombine.signer) (by decide +kernel)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_batch_code : CodeAt image 0x5cb8 TopBatch.code :=
  codeAt TopBatch.signer_at (by decide +kernel)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem top_batch_image : TopBatch.BatchImage image 0x5808 :=
  ⟨by rw [show TopCombine.loc 0x5808 300 = 0x5cb8 by decide +kernel]; exact top_batch_code,
    top_combine_code⟩
end
end Alias29.U2752.SignerLog
