import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet220 := gatherRead (eval% gatherData 32 1 2 0)
def packet221 := gatherRead (eval% gatherData 32 1 2 1)
def packet222 := gatherRead (eval% gatherData 32 1 2 2)
def packet223 := gatherRead (eval% gatherData 32 1 2 3)
def packet224 := gatherRead (eval% gatherData 32 1 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 2 l i o (p i o)
theorem packet220_ok : A 0 packet220 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet221_ok : A 1 packet221 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet222_ok : A 2 packet222 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet223_ok : A 3 packet223 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet224_ok : A 4 packet224 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
