import SignHT3LegacyCode2752
import TopHashCode
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The HT3 tip and matched-pair window at 0x5b40 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_hash_code : CodeAt image 0x5b40 TopHash.code :=
  codeAt (show CodeAt Signer.image 0x5b40 TopHash.code from TopHash.signerLegacy) (by decide +kernel)

#print axioms top_hash_code
end Alias29.U2752.SignerLog
