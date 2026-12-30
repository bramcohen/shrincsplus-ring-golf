import TopSeekCode
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The HT3 seek window at 0x5a3c is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem top_seek_code : CodeAt image 0x5a3c TopSeek.code :=
  codeAt TopSeek.signer (by decide +kernel)

#print axioms top_seek_code
end Alias29.U2752.SignerLog
