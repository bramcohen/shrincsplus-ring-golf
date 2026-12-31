import SubsetPrice
namespace Short2755.Primary.Trio.Track
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {J : Type} [DecidableEq J]
def dormant (t : ℕ) : ℚ := if t < 2 then 0 else if t < 4 then 1024/3840 else if t=4 then
     121/(120*4) else if t=5 then 961/(960*4) else 1/4
def recent (t : ℕ) (seven : Bool) : ℚ :=
 if t=13 then (if seven then 4/7 else 1/2) else 0
end
end Short2755.Primary.Trio.Track
