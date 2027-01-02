import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet350 := gatherRead (eval% gatherCached 64 1 5 0)
def packet351 := gatherRead (eval% gatherCached 64 1 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 5 l i o (p i o)
theorem packet350_ok : A 0 packet350 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet351_ok : A 1 packet351 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
