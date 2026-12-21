import Uniform2754OrderedPhysicalRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 8500000
theorem rounded10 :
    ∀ n ∈ Icc 29 77, projection (1,0,n) ≤ ticks (1,0,n) 0 := by
  decide +kernel
#print axioms rounded10
end Uniform2754.PriceBridge.OrderedReserve
