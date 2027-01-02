import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet530 := gatherRead (eval% gatherCached 16 9 3 0)
def packet531 := gatherRead (eval% gatherCached 16 9 3 1)
def packet532 := gatherRead (eval% gatherCached 16 9 3 2)
def packet533 := gatherRead (eval% gatherCached 16 9 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 3 l i o (p i o)
theorem packet530_ok : A 0 packet530 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet531_ok : A 1 packet531 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet532_ok : A 2 packet532 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet533_ok : A 3 packet533 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
