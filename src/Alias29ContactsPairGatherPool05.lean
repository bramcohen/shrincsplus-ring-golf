import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet050 := pick4 z0 z0 z0 z0
theorem packet050_ok : ∀ i o : Bool, agrees 16 0 5 0 i o (packet050 i o) := agrees4
def packet051 := pick4 z0 z0 z0 z0
theorem packet051_ok : ∀ i o : Bool, agrees 16 0 5 1 i o (packet051 i o) := agrees4
end Alias29.PairLite
