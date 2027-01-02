import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet260 := gatherRead (eval% gatherData 32 1 6 0)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 6 l i o (p i o)
theorem packet260_ok : A 0 packet260 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
