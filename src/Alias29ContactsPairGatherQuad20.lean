import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet200 := gatherRead (eval% gatherCached 32 1 0 0)
def packet201 := gatherRead (eval% gatherCached 32 1 0 1)
def packet202 := gatherRead (eval% gatherCached 32 1 0 2)
def packet203 := gatherRead (eval% gatherCached 32 1 0 3)
def packet204 := gatherRead (eval% gatherCached 32 1 0 4)
def packet205 := gatherRead (eval% gatherCached 32 1 0 5)
def packet206 := gatherRead (eval% gatherCached 32 1 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 32 1 0 l i o (p i o)
theorem packet200_ok : A 0 packet200 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet201_ok : A 1 packet201 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet202_ok : A 2 packet202 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet203_ok : A 3 packet203 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet204_ok : A 4 packet204 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet205_ok : A 5 packet205 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet206_ok : A 6 packet206 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
