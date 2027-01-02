import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet440 := gatherRead (eval% gatherCached 16 2 4 0)
def packet441 := gatherRead (eval% gatherCached 16 2 4 1)
def packet442 := gatherRead (eval% gatherCached 16 2 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 4 l i o (p i o)
theorem packet440_ok : A 0 packet440 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet441_ok : A 1 packet441 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet442_ok : A 2 packet442 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
