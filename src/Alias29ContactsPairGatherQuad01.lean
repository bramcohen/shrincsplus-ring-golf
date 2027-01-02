import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet010 := gatherRead (eval% gatherData 16 0 1 0)
def packet011 := gatherRead (eval% gatherData 16 0 1 1)
def packet012 := gatherRead (eval% gatherData 16 0 1 2)
def packet013 := gatherRead (eval% gatherData 16 0 1 3)
def packet014 := gatherRead (eval% gatherData 16 0 1 4)
def packet015 := gatherRead (eval% gatherData 16 0 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 0 1 l i o (p i o)
theorem packet010_ok : A 0 packet010 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet011_ok : A 1 packet011 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet012_ok : A 2 packet012 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet013_ok : A 3 packet013 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet014_ok : A 4 packet014 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet015_ok : A 5 packet015 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
