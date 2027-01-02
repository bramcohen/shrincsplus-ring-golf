import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet130 := gatherRead (eval% gatherData 16 1 3 0)
def packet131 := gatherRead (eval% gatherData 16 1 3 1)
def packet132 := gatherRead (eval% gatherData 16 1 3 2)
def packet133 := gatherRead (eval% gatherData 16 1 3 3)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 3 l i o (p i o)
theorem packet130_ok : A 0 packet130 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet131_ok : A 1 packet131 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet132_ok : A 2 packet132 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet133_ok : A 3 packet133 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
