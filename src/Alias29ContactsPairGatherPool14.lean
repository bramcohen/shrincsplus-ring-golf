import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet140 := pick4 z0 z0 z0 z0
theorem packet140_ok : ∀ i o : Bool, agrees 16 1 4 0 i o (packet140 i o) := agrees4
def packet141 := pick4 z0 z0 z0 z0
theorem packet141_ok : ∀ i o : Bool, agrees 16 1 4 1 i o (packet141 i o) := agrees4
def packet142 := pick4 z0 z0 z0 z0
theorem packet142_ok : ∀ i o : Bool, agrees 16 1 4 2 i o (packet142 i o) := agrees4
end Alias29.PairLite
