import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet450 := gatherRead (eval% gatherCached 16 2 5 0)
def packet451 := gatherRead (eval% gatherCached 16 2 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 5 l i o (p i o)
theorem packet450_ok : A 0 packet450 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet451_ok : A 1 packet451 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
