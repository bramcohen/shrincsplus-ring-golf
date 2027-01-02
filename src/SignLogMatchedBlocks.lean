import SignHT3LegacyCode2752
import TopHashCode
import SignLogTransport2752
import SignLogTopTwinsCode
import SignLogTopSeekCode
import SignLogTopBatchImage
import HT3Matched2752
namespace Alias29.U2752.SignerLog
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_hash_code : CodeAt image 0x5b40 TopHash.code :=
  codeAt (show CodeAt Signer.image 0x5b40 TopHash.code from TopHash.signerLegacy) (by decide +kernel)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem matched_blocks : HT3.Matched.Blocks image 0x5808 :=
  ⟨by rw [show TopCombine.loc 0x5808 206 = 0x5b40 by decide +kernel]; exact top_hash_code,
    by rw [show TopCombine.loc 0x5808 283 = 0x5c74 by decide +kernel]; exact top_twins_code,
    by rw [show TopCombine.loc 0x5808 141 = 0x5a3c by decide +kernel]; exact top_seek_code,
    top_batch_image⟩
end
end Alias29.U2752.SignerLog
