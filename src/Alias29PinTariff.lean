import Alias29PinSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
def minimumAge (r : ℕ) := if r=1 then 10 else if r=2 then 9 else 8
def firstCharge (r earliest latest : ℕ) :=
 if latest < minimumAge r then 0 else 2^(11-max earliest (minimumAge r))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
