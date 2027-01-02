import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet020 := gatherRead (eval% gatherData 16 0 2 0)
def packet021 := gatherRead (eval% gatherData 16 0 2 1)
def packet022 := gatherRead (eval% gatherData 16 0 2 2)
def packet023 := gatherRead (eval% gatherData 16 0 2 3)
def packet024 := gatherRead (eval% gatherData 16 0 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 2 l i o (p i o)
theorem packet020_ok : A 0 packet020 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet021_ok : A 1 packet021 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet022_ok : A 2 packet022 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet023_ok : A 3 packet023 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet024_ok : A 4 packet024 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
