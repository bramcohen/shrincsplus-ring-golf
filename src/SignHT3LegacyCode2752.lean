import TopHashCode
import TopTwinsCode

/-! See docs/reduction/SignHT3LegacyCode2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem TopHash.signerLegacy : CodeAt Signer.image 0x5b40 TopHash.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem TopTwins.signerLegacy : CodeAt Signer.image 0x5c74 TopTwins.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

end Alias29.U2752
