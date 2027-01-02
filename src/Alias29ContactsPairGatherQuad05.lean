import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet050 := gatherRead (eval% gatherData 16 0 5 0)
def packet051 := gatherRead (eval% gatherData 16 0 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 5 l i o (p i o)
theorem packet050_ok : A 0 packet050 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet051_ok : A 1 packet051 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
