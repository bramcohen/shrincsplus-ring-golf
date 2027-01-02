import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet030 := gatherRead (eval% gatherData 16 0 3 0)
def packet031 := gatherRead (eval% gatherData 16 0 3 1)
def packet032 := gatherRead (eval% gatherData 16 0 3 2)
def packet033 := gatherRead (eval% gatherData 16 0 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 3 l i o (p i o)
theorem packet030_ok : A 0 packet030 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet031_ok : A 1 packet031 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet032_ok : A 2 packet032 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet033_ok : A 3 packet033 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
