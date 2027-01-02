import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet030 := pick4 z0 z0 z0 z0
theorem packet030_ok : ∀ i o : Bool, agrees 16 0 3 0 i o (packet030 i o) := agrees4
def packet031 := pick4 z0 z0 z0 z0
theorem packet031_ok : ∀ i o : Bool, agrees 16 0 3 1 i o (packet031 i o) := agrees4
def packet032 := pick4 z0 z0 z0 z0
theorem packet032_ok : ∀ i o : Bool, agrees 16 0 3 2 i o (packet032 i o) := agrees4
def packet033 := pick4 z0 z0 z0 z0
theorem packet033_ok : ∀ i o : Bool, agrees 16 0 3 3 i o (packet033 i o) := agrees4
end Alias29.PairLite
