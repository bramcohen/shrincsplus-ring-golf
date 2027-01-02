import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet210 := gatherRead (eval% gatherData 32 1 1 0)
def packet211 := gatherRead (eval% gatherData 32 1 1 1)
def packet212 := gatherRead (eval% gatherData 32 1 1 2)
def packet213 := gatherRead (eval% gatherData 32 1 1 3)
def packet214 := gatherRead (eval% gatherData 32 1 1 4)
def packet215 := gatherRead (eval% gatherData 32 1 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 1 l i o (p i o)
theorem packet210_ok : A 0 packet210 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet211_ok : A 1 packet211 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet212_ok : A 2 packet212 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet213_ok : A 3 packet213 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet214_ok : A 4 packet214 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet215_ok : A 5 packet215 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
