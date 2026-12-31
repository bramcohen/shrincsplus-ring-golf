import Alias29PinWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
def endCount (n : ℕ) := if n ≤ 4 then smallCount n else if n=5 then 27 else if n=6 then 84 else
 4^n*280000/denom
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
