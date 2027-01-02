import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet340 := gatherRead (eval% gatherCached 64 1 4 0)
def packet341 := gatherRead (eval% gatherCached 64 1 4 1)
def packet342 := gatherRead (eval% gatherCached 64 1 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 4 l i o (p i o)
theorem packet340_ok : A 0 packet340 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet341_ok : A 1 packet341 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet342_ok : A 2 packet342 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
