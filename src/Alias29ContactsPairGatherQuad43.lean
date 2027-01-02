import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet430 := gatherRead (eval% gatherCached 16 2 3 0)
def packet431 := gatherRead (eval% gatherCached 16 2 3 1)
def packet432 := gatherRead (eval% gatherCached 16 2 3 2)
def packet433 := gatherRead (eval% gatherCached 16 2 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 3 l i o (p i o)
theorem packet430_ok : A 0 packet430 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet431_ok : A 1 packet431 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet432_ok : A 2 packet432 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet433_ok : A 3 packet433 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
