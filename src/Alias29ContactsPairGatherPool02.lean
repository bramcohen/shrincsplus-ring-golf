import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet020 := pick4 z0 z0 z0 z0
theorem packet020_ok : ∀ i o : Bool, agrees 16 0 2 0 i o (packet020 i o) := agrees4
def packet021 := pick4 z0 z0 z0 z0
theorem packet021_ok : ∀ i o : Bool, agrees 16 0 2 1 i o (packet021 i o) := agrees4
def packet022 := pick4 z0 z0 z0 z0
theorem packet022_ok : ∀ i o : Bool, agrees 16 0 2 2 i o (packet022 i o) := agrees4
def packet023 := pick4 z0 z0 z0 z0
theorem packet023_ok : ∀ i o : Bool, agrees 16 0 2 3 i o (packet023 i o) := agrees4
def packet024 := pick4 z0 z0 z0 z0
theorem packet024_ok : ∀ i o : Bool, agrees 16 0 2 4 i o (packet024 i o) := agrees4
end Alias29.PairLite
