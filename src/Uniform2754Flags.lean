import Alias29Eligible
import Alias29IntegerAdjusted
import Alias29PayCases
namespace Short2755.Primary.RootGame.Alias29.Reentry.Early
open Contacts Paths _root_.Alias29
set_option maxHeartbeats 2500000
def allowed (b : ℕ) (s : Count) :=
 s.k+s.x+s.y+s.z < 11 ∧ (b=0 → s.x=0) ∧ (b≤1 → s.y=0) ∧ (b≤2 → s.z=0)
end Short2755.Primary.RootGame.Alias29.Reentry.Early
