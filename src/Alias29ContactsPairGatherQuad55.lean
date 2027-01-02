import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet550 := gatherRead (eval% gatherCached 16 9 5 0)
def packet551 := gatherRead (eval% gatherCached 16 9 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 5 l i o (p i o)
theorem packet550_ok : A 0 packet550 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet551_ok : A 1 packet551 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
