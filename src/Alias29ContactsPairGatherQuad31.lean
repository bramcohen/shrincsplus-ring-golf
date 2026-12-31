import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet310 := gatherRead (eval% gatherCached 64 1 1 0)
def packet311 := gatherRead (eval% gatherCached 64 1 1 1)
def packet312 := gatherRead (eval% gatherCached 64 1 1 2)
def packet313 := gatherRead (eval% gatherCached 64 1 1 3)
def packet314 := gatherRead (eval% gatherCached 64 1 1 4)
def packet315 := gatherRead (eval% gatherCached 64 1 1 5)
theorem packet310_ok (i o : Bool) : agrees 64 1 1 0 i o (packet310 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet310_ok
theorem packet311_ok (i o : Bool) : agrees 64 1 1 1 i o (packet311 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet311_ok
theorem packet312_ok (i o : Bool) : agrees 64 1 1 2 i o (packet312 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet312_ok
theorem packet313_ok (i o : Bool) : agrees 64 1 1 3 i o (packet313 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet313_ok
theorem packet314_ok (i o : Bool) : agrees 64 1 1 4 i o (packet314 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet314_ok
theorem packet315_ok (i o : Bool) : agrees 64 1 1 5 i o (packet315 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet315_ok
end Alias29.PairLite
