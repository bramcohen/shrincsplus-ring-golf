import SignHT3LegacyCode2752
import TopTwinsCode
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The HT3 twin-scan window at 0x5c74 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_twins_code : CodeAt image 0x5c74 TopTwins.code :=
  codeAt (show CodeAt Signer.image 0x5c74 TopTwins.code from TopTwins.signerLegacy) (by decide +kernel)

#print axioms top_twins_code
end Alias29.U2752.SignerLog
