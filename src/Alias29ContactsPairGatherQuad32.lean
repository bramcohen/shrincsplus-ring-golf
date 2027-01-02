import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet320 := gatherRead (eval% gatherCached 64 1 2 0)
def packet321 := gatherRead (eval% gatherCached 64 1 2 1)
def packet322 := gatherRead (eval% gatherCached 64 1 2 2)
def packet323 := gatherRead (eval% gatherCached 64 1 2 3)
def packet324 := gatherRead (eval% gatherCached 64 1 2 4)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 2 l i o (p i o)
theorem packet320_ok : A 0 packet320 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet321_ok : A 1 packet321 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet322_ok : A 2 packet322 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet323_ok : A 3 packet323 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet324_ok : A 4 packet324 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
