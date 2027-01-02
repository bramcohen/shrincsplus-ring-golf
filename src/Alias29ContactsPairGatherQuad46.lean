import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet460 := gatherRead (eval% gatherCached 16 2 6 0)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 6 l i o (p i o)
theorem packet460_ok : A 0 packet460 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
