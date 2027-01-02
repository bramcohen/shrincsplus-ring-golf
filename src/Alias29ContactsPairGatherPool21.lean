import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet210 := pick4 z0 z0 z0 z0
theorem packet210_ok : ∀ i o : Bool, agrees 32 1 1 0 i o (packet210 i o) := agrees4
def packet211 := pick4 z0 z0 z0 z0
theorem packet211_ok : ∀ i o : Bool, agrees 32 1 1 1 i o (packet211 i o) := agrees4
def packet212 := pick4 z0 z0 z0 z0
theorem packet212_ok : ∀ i o : Bool, agrees 32 1 1 2 i o (packet212 i o) := agrees4
def packet213 := pick4 z0 z0 z0 z0
theorem packet213_ok : ∀ i o : Bool, agrees 32 1 1 3 i o (packet213 i o) := agrees4
def packet214 := pick4 z0 z0 z0 z0
theorem packet214_ok : ∀ i o : Bool, agrees 32 1 1 4 i o (packet214 i o) := agrees4
def packet215 := pick4 z0 z0 z0 z0
theorem packet215_ok : ∀ i o : Bool, agrees 32 1 1 5 i o (packet215 i o) := agrees4
end Alias29.PairLite
