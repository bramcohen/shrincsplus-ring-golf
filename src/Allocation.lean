import PoolCharge
namespace Short2755.Primary.PathRepair
open Shared
set_option maxHeartbeats 2000000
def Supports (x a p : ℚ) : Prop :=
 ∀ t : ℚ, 0 ≤ t → t ≤ 1 → t*x - a*d .equal*t^2 ≤ p
structure Slice where
 mass : ℚ
 weight : ℚ
 bill : ℚ
 valid : Supports mass weight bill
end Short2755.Primary.PathRepair
