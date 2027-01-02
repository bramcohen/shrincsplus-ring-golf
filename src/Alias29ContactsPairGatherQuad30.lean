import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet300 := gatherRead (eval% gatherCached 64 1 0 0)
def packet301 := gatherRead (eval% gatherCached 64 1 0 1)
def packet302 := gatherRead (eval% gatherCached 64 1 0 2)
def packet303 := gatherRead (eval% gatherCached 64 1 0 3)
def packet304 := gatherRead (eval% gatherCached 64 1 0 4)
def packet305 := gatherRead (eval% gatherCached 64 1 0 5)
def packet306 := gatherRead (eval% gatherCached 64 1 0 6)
private abbrev A (l : Nat) (p : Bool → Bool → Nat → Nat) := ∀ i o : Bool, agrees 64 1 0 l i o (p i o)
theorem packet300_ok : A 0 packet300 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet301_ok : A 1 packet301 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet302_ok : A 2 packet302 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet303_ok : A 3 packet303 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet304_ok : A 4 packet304 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet305_ok : A 5 packet305 := by intro i o; cases i <;> cases o <;> decide +kernel
theorem packet306_ok : A 6 packet306 := by intro i o; cases i <;> cases o <;> decide +kernel
end Alias29.PairLite
