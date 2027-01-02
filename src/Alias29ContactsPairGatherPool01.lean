import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet010 := pick4 z0 z0 z0 z0
theorem packet010_ok : ∀ i o : Bool, agrees 16 0 1 0 i o (packet010 i o) := agrees4
def packet011 := pick4 z0 z0 z0 z0
theorem packet011_ok : ∀ i o : Bool, agrees 16 0 1 1 i o (packet011 i o) := agrees4
def packet012 := pick4 z0 z0 z0 z0
theorem packet012_ok : ∀ i o : Bool, agrees 16 0 1 2 i o (packet012 i o) := agrees4
def packet013 := pick4 z0 z0 z0 z0
theorem packet013_ok : ∀ i o : Bool, agrees 16 0 1 3 i o (packet013 i o) := agrees4
def packet014 := pick4 z0 z0 z0 z0
theorem packet014_ok : ∀ i o : Bool, agrees 16 0 1 4 i o (packet014 i o) := agrees4
def packet015 := pick4 z0 z0 z0 z0
theorem packet015_ok : ∀ i o : Bool, agrees 16 0 1 5 i o (packet015 i o) := agrees4
end Alias29.PairLite
