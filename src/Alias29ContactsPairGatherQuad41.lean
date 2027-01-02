import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet410 := gatherRead (eval% gatherCached 16 2 1 0)
def packet411 := gatherRead (eval% gatherCached 16 2 1 1)
def packet412 := gatherRead (eval% gatherCached 16 2 1 2)
def packet413 := gatherRead (eval% gatherCached 16 2 1 3)
def packet414 := gatherRead (eval% gatherCached 16 2 1 4)
def packet415 := gatherRead (eval% gatherCached 16 2 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 1 l i o (p i o)
theorem packet410_ok : A 0 packet410 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet411_ok : A 1 packet411 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet412_ok : A 2 packet412 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet413_ok : A 3 packet413 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet414_ok : A 4 packet414 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet415_ok : A 5 packet415 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
