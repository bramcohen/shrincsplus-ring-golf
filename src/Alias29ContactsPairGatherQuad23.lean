import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet230 := gatherRead (eval% gatherData 32 1 3 0)
def packet231 := gatherRead (eval% gatherData 32 1 3 1)
def packet232 := gatherRead (eval% gatherData 32 1 3 2)
def packet233 := gatherRead (eval% gatherData 32 1 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 3 l i o (p i o)
theorem packet230_ok : A 0 packet230 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet231_ok : A 1 packet231 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet232_ok : A 2 packet232 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet233_ok : A 3 packet233 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
