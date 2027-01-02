import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet000 := gatherRead (eval% gatherCached 16 0 0 0)
def packet001 := gatherRead (eval% gatherCached 16 0 0 1)
def packet002 := gatherRead (eval% gatherCached 16 0 0 2)
def packet003 := gatherRead (eval% gatherCached 16 0 0 3)
def packet004 := gatherRead (eval% gatherCached 16 0 0 4)
def packet005 := gatherRead (eval% gatherCached 16 0 0 5)
def packet006 := gatherRead (eval% gatherCached 16 0 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 0 l i o (p i o)
theorem packet000_ok : A 0 packet000 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet001_ok : A 1 packet001 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet002_ok : A 2 packet002 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet003_ok : A 3 packet003 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet004_ok : A 4 packet004 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet005_ok : A 5 packet005 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet006_ok : A 6 packet006 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
