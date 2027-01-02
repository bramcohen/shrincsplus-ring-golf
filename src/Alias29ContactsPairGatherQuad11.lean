import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet110 := gatherRead (eval% gatherData 16 1 1 0)
def packet111 := gatherRead (eval% gatherData 16 1 1 1)
def packet112 := gatherRead (eval% gatherData 16 1 1 2)
def packet113 := gatherRead (eval% gatherData 16 1 1 3)
def packet114 := gatherRead (eval% gatherData 16 1 1 4)
def packet115 := gatherRead (eval% gatherData 16 1 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 1 l i o (p i o)
theorem packet110_ok : A 0 packet110 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet111_ok : A 1 packet111 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet112_ok : A 2 packet112 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet113_ok : A 3 packet113 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet114_ok : A 4 packet114 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet115_ok : A 5 packet115 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
