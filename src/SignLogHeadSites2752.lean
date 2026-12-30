import SignLogHeadClear2752
import SignLogHeadAppend2752
import SignLogHeadExtend2752
import SignLogCode2752

/-! Shared indexed routines on the capped signer. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

theorem clearSite : CodeAt SignerLog.image 0x3be8 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem appendSite : Append.Site SignerLog.image :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

end Alias29.U2752.LogHeads
