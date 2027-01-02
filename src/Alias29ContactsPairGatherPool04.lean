import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet040 := pick4 z0 z0 z0 z0
theorem packet040_ok : ∀ i o : Bool, agrees 16 0 4 0 i o (packet040 i o) := agrees4
def packet041 := pick4 z0 z0 z0 z0
theorem packet041_ok : ∀ i o : Bool, agrees 16 0 4 1 i o (packet041 i o) := agrees4
def packet042 := pick4 z0 z0 z0 z0
theorem packet042_ok : ∀ i o : Bool, agrees 16 0 4 2 i o (packet042 i o) := agrees4
end Alias29.PairLite
