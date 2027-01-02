import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet520 := gatherRead (eval% gatherCached 16 9 2 0)
def packet521 := gatherRead (eval% gatherCached 16 9 2 1)
def packet522 := gatherRead (eval% gatherCached 16 9 2 2)
def packet523 := gatherRead (eval% gatherCached 16 9 2 3)
def packet524 := gatherRead (eval% gatherCached 16 9 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 2 l i o (p i o)
theorem packet520_ok : A 0 packet520 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet521_ok : A 1 packet521 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet522_ok : A 2 packet522 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet523_ok : A 3 packet523 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet524_ok : A 4 packet524 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
