import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet420 := gatherRead (eval% gatherCached 16 2 2 0)
def packet421 := gatherRead (eval% gatherCached 16 2 2 1)
def packet422 := gatherRead (eval% gatherCached 16 2 2 2)
def packet423 := gatherRead (eval% gatherCached 16 2 2 3)
def packet424 := gatherRead (eval% gatherCached 16 2 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 2 2 l i o (p i o)
theorem packet420_ok : A 0 packet420 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet421_ok : A 1 packet421 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet422_ok : A 2 packet422 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet423_ok : A 3 packet423 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet424_ok : A 4 packet424 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
