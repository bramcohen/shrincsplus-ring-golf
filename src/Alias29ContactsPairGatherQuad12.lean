import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet120 := gatherRead (eval% gatherData 16 1 2 0)
def packet121 := gatherRead (eval% gatherData 16 1 2 1)
def packet122 := gatherRead (eval% gatherData 16 1 2 2)
def packet123 := gatherRead (eval% gatherData 16 1 2 3)
def packet124 := gatherRead (eval% gatherData 16 1 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 2 l i o (p i o)
theorem packet120_ok : A 0 packet120 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet121_ok : A 1 packet121 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet122_ok : A 2 packet122 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet123_ok : A 3 packet123 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet124_ok : A 4 packet124 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
