import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet240 := pick4 z0 z0 z0 z0
theorem packet240_ok : ∀ i o : Bool, agrees 32 1 4 0 i o (packet240 i o) := agrees4
def packet241 := pick4 z0 z0 z0 z0
theorem packet241_ok : ∀ i o : Bool, agrees 32 1 4 1 i o (packet241 i o) := agrees4
def packet242 := pick4 z0 z0 z0 z0
theorem packet242_ok : ∀ i o : Bool, agrees 32 1 4 2 i o (packet242 i o) := agrees4
end Alias29.PairLite
