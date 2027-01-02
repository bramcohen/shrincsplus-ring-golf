import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet330 := gatherRead (eval% gatherCached 64 1 3 0)
def packet331 := gatherRead (eval% gatherCached 64 1 3 1)
def packet332 := gatherRead (eval% gatherCached 64 1 3 2)
def packet333 := gatherRead (eval% gatherCached 64 1 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 3 l i o (p i o)
theorem packet330_ok : A 0 packet330 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet331_ok : A 1 packet331 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet332_ok : A 2 packet332 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet333_ok : A 3 packet333 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
