import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet130 := pick4 z0 z0 z0 z0
theorem packet130_ok : ∀ i o : Bool, agrees 16 1 3 0 i o (packet130 i o) := agrees4
def packet131 := pick4 z0 z0 z0 z0
theorem packet131_ok : ∀ i o : Bool, agrees 16 1 3 1 i o (packet131 i o) := agrees4
def packet132 := pick4 z0 z0 z0 z0
theorem packet132_ok : ∀ i o : Bool, agrees 16 1 3 2 i o (packet132 i o) := agrees4
def packet133 := pick4 z0 z0 z0 z0
theorem packet133_ok : ∀ i o : Bool, agrees 16 1 3 3 i o (packet133 i o) := agrees4
end Alias29.PairLite
