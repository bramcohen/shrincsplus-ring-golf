import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet220 := pick4 z0 z0 z0 z0
theorem packet220_ok : ∀ i o : Bool, agrees 32 1 2 0 i o (packet220 i o) := agrees4
def packet221 := pick4 z0 z0 z0 z0
theorem packet221_ok : ∀ i o : Bool, agrees 32 1 2 1 i o (packet221 i o) := agrees4
def packet222 := pick4 z0 z0 z0 z0
theorem packet222_ok : ∀ i o : Bool, agrees 32 1 2 2 i o (packet222 i o) := agrees4
def packet223 := pick4 z0 z0 z0 z0
theorem packet223_ok : ∀ i o : Bool, agrees 32 1 2 3 i o (packet223 i o) := agrees4
def packet224 := pick4 z0 z0 z0 z0
theorem packet224_ok : ∀ i o : Bool, agrees 32 1 2 4 i o (packet224 i o) := agrees4
end Alias29.PairLite
