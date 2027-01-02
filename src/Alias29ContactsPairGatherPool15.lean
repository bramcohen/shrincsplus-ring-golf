import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet150 := pick4 z0 z0 z0 z0
theorem packet150_ok : ∀ i o : Bool, agrees 16 1 5 0 i o (packet150 i o) := agrees4
def packet151 := pick4 z0 z0 z0 z0
theorem packet151_ok : ∀ i o : Bool, agrees 16 1 5 1 i o (packet151 i o) := agrees4
end Alias29.PairLite
