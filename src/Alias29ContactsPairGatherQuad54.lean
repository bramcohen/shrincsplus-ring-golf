import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet540 := gatherRead (eval% gatherCached 16 9 4 0)
def packet541 := gatherRead (eval% gatherCached 16 9 4 1)
def packet542 := gatherRead (eval% gatherCached 16 9 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 4 l i o (p i o)
theorem packet540_ok : A 0 packet540 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet541_ok : A 1 packet541 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet542_ok : A 2 packet542 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
