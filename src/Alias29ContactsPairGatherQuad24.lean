import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet240 := gatherRead (eval% gatherData 32 1 4 0)
def packet241 := gatherRead (eval% gatherData 32 1 4 1)
def packet242 := gatherRead (eval% gatherData 32 1 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 4 l i o (p i o)
theorem packet240_ok : A 0 packet240 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet241_ok : A 1 packet241 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet242_ok : A 2 packet242 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
