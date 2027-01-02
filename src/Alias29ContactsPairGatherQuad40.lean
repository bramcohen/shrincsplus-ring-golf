import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet400 := gatherRead (eval% gatherCached 16 2 0 0)
def packet401 := gatherRead (eval% gatherCached 16 2 0 1)
def packet402 := gatherRead (eval% gatherCached 16 2 0 2)
def packet403 := gatherRead (eval% gatherCached 16 2 0 3)
def packet404 := gatherRead (eval% gatherCached 16 2 0 4)
def packet405 := gatherRead (eval% gatherCached 16 2 0 5)
def packet406 := gatherRead (eval% gatherCached 16 2 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 0 l i o (p i o)
theorem packet400_ok : A 0 packet400 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet401_ok : A 1 packet401 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet402_ok : A 2 packet402 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet403_ok : A 3 packet403 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet404_ok : A 4 packet404 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet405_ok : A 5 packet405 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet406_ok : A 6 packet406 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
