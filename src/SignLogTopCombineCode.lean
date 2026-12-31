import TopCombineCode
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The 33-word HT3 combine window is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_combine_code : TopCombine.Code image 0x5808 :=
  show CodeAt image (TopCombine.loc 0x5808 318) TopCombine.code from
    codeAt (show CodeAt Signer.image (TopCombine.loc 0x5808 318) TopCombine.code from
      TopCombine.signer) (by decide +kernel)

#print axioms top_combine_code
end Alias29.U2752.SignerLog
