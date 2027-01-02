import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet060 := pick4 z0 z0 z0 z0
theorem packet060_ok : ∀ i o : Bool, agrees 16 0 6 0 i o (packet060 i o) := agrees4
end Alias29.PairLite
