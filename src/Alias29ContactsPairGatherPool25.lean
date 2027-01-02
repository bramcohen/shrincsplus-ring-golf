import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet250 := pick4 z0 z0 z0 z0
theorem packet250_ok : ∀ i o : Bool, agrees 32 1 5 0 i o (packet250 i o) := agrees4
def packet251 := pick4 z0 z0 z0 z0
theorem packet251_ok : ∀ i o : Bool, agrees 32 1 5 1 i o (packet251 i o) := agrees4
end Alias29.PairLite
