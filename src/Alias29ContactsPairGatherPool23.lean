import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet230 := pick4 z0 z0 z0 z0
theorem packet230_ok : ∀ i o : Bool, agrees 32 1 3 0 i o (packet230 i o) := agrees4
def packet231 := pick4 z0 z0 z0 z0
theorem packet231_ok : ∀ i o : Bool, agrees 32 1 3 1 i o (packet231 i o) := agrees4
def packet232 := pick4 z0 z0 z0 z0
theorem packet232_ok : ∀ i o : Bool, agrees 32 1 3 2 i o (packet232 i o) := agrees4
def packet233 := pick4 z0 z0 z0 z0
theorem packet233_ok : ∀ i o : Bool, agrees 32 1 3 3 i o (packet233 i o) := agrees4
end Alias29.PairLite
