import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet510 := gatherRead (eval% gatherCached 16 9 1 0)
def packet511 := gatherRead (eval% gatherCached 16 9 1 1)
def packet512 := gatherRead (eval% gatherCached 16 9 1 2)
def packet513 := gatherRead (eval% gatherCached 16 9 1 3)
def packet514 := gatherRead (eval% gatherCached 16 9 1 4)
def packet515 := gatherRead (eval% gatherCached 16 9 1 5)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 16 9 1 l i o (p i o)
theorem packet510_ok : A 0 packet510 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet511_ok : A 1 packet511 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet512_ok : A 2 packet512 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet513_ok : A 3 packet513 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet514_ok : A 4 packet514 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet515_ok : A 5 packet515 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
