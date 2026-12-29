import SignLogTopHashCode
import SignLogTopTwinsCode
import SignLogTopSeekCode
import SignLogTopBatchImage
import HT3Matched2752

/-! Statement and proofs; built by the lead before landing.

The four code windows of the matched-pair step at 0x5808 are unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem matched_blocks : HT3.Matched.Blocks image 0x5808 :=
  ⟨by rw [show TopCombine.loc 0x5808 206 = 0x5b40 by decide +kernel]; exact top_hash_code,
    by rw [show TopCombine.loc 0x5808 283 = 0x5c74 by decide +kernel]; exact top_twins_code,
    by rw [show TopCombine.loc 0x5808 141 = 0x5a3c by decide +kernel]; exact top_seek_code,
    top_batch_image⟩

#print axioms matched_blocks
end Alias29.U2752.SignerLog
