import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet140 := gatherRead (eval% gatherData 16 1 4 0)
def packet141 := gatherRead (eval% gatherData 16 1 4 1)
def packet142 := gatherRead (eval% gatherData 16 1 4 2)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 4 l i o (p i o)
theorem packet140_ok : A 0 packet140 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet141_ok : A 1 packet141 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet142_ok : A 2 packet142 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
