import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet110 := pick4 z0 z0 z0 z0
theorem packet110_ok : ∀ i o : Bool, agrees 16 1 1 0 i o (packet110 i o) := agrees4
def packet111 := pick4 z0 z0 z0 z0
theorem packet111_ok : ∀ i o : Bool, agrees 16 1 1 1 i o (packet111 i o) := agrees4
def packet112 := pick4 z0 z0 z0 z0
theorem packet112_ok : ∀ i o : Bool, agrees 16 1 1 2 i o (packet112 i o) := agrees4
def packet113 := pick4 z0 z0 z0 z0
theorem packet113_ok : ∀ i o : Bool, agrees 16 1 1 3 i o (packet113 i o) := agrees4
def packet114 := pick4 z0 z0 z0 z0
theorem packet114_ok : ∀ i o : Bool, agrees 16 1 1 4 i o (packet114 i o) := agrees4
def packet115 := pick4 z0 z0 z0 z0
theorem packet115_ok : ∀ i o : Bool, agrees 16 1 1 5 i o (packet115 i o) := agrees4
end Alias29.PairLite
