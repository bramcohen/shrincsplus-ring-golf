import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet310 := gatherRead (eval% gatherCached 64 1 1 0)
def packet311 := gatherRead (eval% gatherCached 64 1 1 1)
def packet312 := gatherRead (eval% gatherCached 64 1 1 2)
def packet313 := gatherRead (eval% gatherCached 64 1 1 3)
def packet314 := gatherRead (eval% gatherCached 64 1 1 4)
def packet315 := gatherRead (eval% gatherCached 64 1 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 1 l i o (p i o)
theorem packet310_ok : A 0 packet310 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet311_ok : A 1 packet311 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet312_ok : A 2 packet312 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet313_ok : A 3 packet313 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet314_ok : A 4 packet314 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet315_ok : A 5 packet315 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
