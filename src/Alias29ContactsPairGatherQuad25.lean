import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet250 := gatherRead (eval% gatherData 32 1 5 0)
def packet251 := gatherRead (eval% gatherData 32 1 5 1)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 5 l i o (p i o)
theorem packet250_ok : A 0 packet250 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet251_ok : A 1 packet251 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
