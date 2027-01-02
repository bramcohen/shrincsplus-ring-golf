import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet150 := gatherRead (eval% gatherData 16 1 5 0)
def packet151 := gatherRead (eval% gatherData 16 1 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 1 5 l i o (p i o)
theorem packet150_ok : A 0 packet150 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet151_ok : A 1 packet151 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
