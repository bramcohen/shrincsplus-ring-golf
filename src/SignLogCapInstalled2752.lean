import SignLogCapResume2752
import SignLogCode2752

/-! See docs/reduction/SignLogCapInstalled2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem installed : Windows SignerLog.image := by
  constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms installed
end Alias29.U2752.LogCap
