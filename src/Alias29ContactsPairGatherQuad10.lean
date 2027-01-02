import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet100 := gatherRead (eval% gatherCached 16 1 0 0)
def packet101 := gatherRead (eval% gatherCached 16 1 0 1)
def packet102 := gatherRead (eval% gatherCached 16 1 0 2)
def packet103 := gatherRead (eval% gatherCached 16 1 0 3)
def packet104 := gatherRead (eval% gatherCached 16 1 0 4)
def packet105 := gatherRead (eval% gatherCached 16 1 0 5)
def packet106 := gatherRead (eval% gatherCached 16 1 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 0 l i o (p i o)
theorem packet100_ok : A 0 packet100 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet101_ok : A 1 packet101 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet102_ok : A 2 packet102 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet103_ok : A 3 packet103 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet104_ok : A 4 packet104 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet105_ok : A 5 packet105 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet106_ok : A 6 packet106 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
