import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet120 := pick4 z0 z0 z0 z0
theorem packet120_ok : ∀ i o : Bool, agrees 16 1 2 0 i o (packet120 i o) := agrees4
def packet121 := pick4 z0 z0 z0 z0
theorem packet121_ok : ∀ i o : Bool, agrees 16 1 2 1 i o (packet121 i o) := agrees4
def packet122 := pick4 z0 z0 z0 z0
theorem packet122_ok : ∀ i o : Bool, agrees 16 1 2 2 i o (packet122 i o) := agrees4
def packet123 := pick4 z0 z0 z0 z0
theorem packet123_ok : ∀ i o : Bool, agrees 16 1 2 3 i o (packet123 i o) := agrees4
def packet124 := pick4 z0 z0 z0 z0
theorem packet124_ok : ∀ i o : Bool, agrees 16 1 2 4 i o (packet124 i o) := agrees4
end Alias29.PairLite
