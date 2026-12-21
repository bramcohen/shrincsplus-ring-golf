import Uniform2754OrderedPhysicalRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 8500000
theorem rounded01 :
    ∀ n ∈ Icc 29 77, projection (0,1,n) ≤ ticks (0,1,n) 0 := by
  decide +kernel
#print axioms rounded01
end Uniform2754.PriceBridge.OrderedReserve
