import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet360 := gatherRead (eval% gatherCached 64 1 6 0)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 6 l i o (p i o)
theorem packet360_ok : A 0 packet360 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
