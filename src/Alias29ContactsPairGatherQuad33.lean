import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet330 := gatherRead (eval% gatherCached 64 1 3 0)
def packet331 := gatherRead (eval% gatherCached 64 1 3 1)
def packet332 := gatherRead (eval% gatherCached 64 1 3 2)
def packet333 := gatherRead (eval% gatherCached 64 1 3 3)
theorem packet330_ok (i o : Bool) : agrees 64 1 3 0 i o (packet330 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet330_ok
theorem packet331_ok (i o : Bool) : agrees 64 1 3 1 i o (packet331 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet331_ok
theorem packet332_ok (i o : Bool) : agrees 64 1 3 2 i o (packet332 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet332_ok
theorem packet333_ok (i o : Bool) : agrees 64 1 3 3 i o (packet333 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet333_ok
end Alias29.PairLite
