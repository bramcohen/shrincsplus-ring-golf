import Alias29AdaptivePrices
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option maxHeartbeats 40000000
set_option maxRecDepth 80000
set_option exponentiation.threshold 100000
theorem adaptiveH :
    (∑ k, ∑ i, Load.price Windows.tightH k i * adaptivePrice false k i) ≤ 1267759042/10^11 := by
  decide +kernel
#print axioms adaptiveH
end Short2755.Primary.RootGame.Alias29.Reentry
