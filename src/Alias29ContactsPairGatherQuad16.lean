import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet160 := gatherRead (eval% gatherData 16 1 6 0)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 6 l i o (p i o)
theorem packet160_ok : A 0 packet160 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
