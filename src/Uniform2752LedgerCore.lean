import Uniform2754Tail
import Alias29Balance
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
structure Sheet where
 scale : ℚ
 pad : ℚ
 budget : ℚ
 linCap : ℚ
 heavyCap : ℚ
def charge (S : Sheet) (x : ℚ) : ℚ := S.scale * (x * 10^6)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752
