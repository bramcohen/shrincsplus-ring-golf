import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet520 := gatherRead (eval% gatherCached 16 9 2 0)
def packet521 := gatherRead (eval% gatherCached 16 9 2 1)
def packet522 := gatherRead (eval% gatherCached 16 9 2 2)
def packet523 := gatherRead (eval% gatherCached 16 9 2 3)
def packet524 := gatherRead (eval% gatherCached 16 9 2 4)
theorem packet520_ok (i o : Bool) : agrees 16 9 2 0 i o (packet520 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet520_ok
theorem packet521_ok (i o : Bool) : agrees 16 9 2 1 i o (packet521 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet521_ok
theorem packet522_ok (i o : Bool) : agrees 16 9 2 2 i o (packet522 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet522_ok
theorem packet523_ok (i o : Bool) : agrees 16 9 2 3 i o (packet523 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet523_ok
theorem packet524_ok (i o : Bool) : agrees 16 9 2 4 i o (packet524 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet524_ok
end Alias29.PairLite
