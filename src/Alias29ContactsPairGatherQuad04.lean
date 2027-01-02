import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet040 := gatherRead (eval% gatherData 16 0 4 0)
def packet041 := gatherRead (eval% gatherData 16 0 4 1)
def packet042 := gatherRead (eval% gatherData 16 0 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 4 l i o (p i o)
theorem packet040_ok : A 0 packet040 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet041_ok : A 1 packet041 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet042_ok : A 2 packet042 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
