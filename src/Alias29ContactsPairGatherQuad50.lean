import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet500 := gatherRead (eval% gatherCached 16 9 0 0)
def packet501 := gatherRead (eval% gatherCached 16 9 0 1)
def packet502 := gatherRead (eval% gatherCached 16 9 0 2)
def packet503 := gatherRead (eval% gatherCached 16 9 0 3)
def packet504 := gatherRead (eval% gatherCached 16 9 0 4)
def packet505 := gatherRead (eval% gatherCached 16 9 0 5)
def packet506 := gatherRead (eval% gatherCached 16 9 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 0 l i o (p i o)
theorem packet500_ok : A 0 packet500 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet501_ok : A 1 packet501 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet502_ok : A 2 packet502 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet503_ok : A 3 packet503 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet504_ok : A 4 packet504 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet505_ok : A 5 packet505 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet506_ok : A 6 packet506 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
