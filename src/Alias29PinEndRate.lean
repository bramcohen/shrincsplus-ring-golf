import Alias29PinChain
import Alias29PinLongSegment
import Alias29ContactsTail
import Alias29ContactsEvents
import Alias29ContactsRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
def endUnits : Status → ℕ
 | .pending => 1
 | .centered => 0
 | .released a i _ _ => if 4*a+i+1+11 ≤ 36 then 1 else 8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
