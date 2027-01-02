import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet440 := gatherRead (eval% gatherCached 16 2 4 0)
def packet441 := gatherRead (eval% gatherCached 16 2 4 1)
def packet442 := gatherRead (eval% gatherCached 16 2 4 2)
theorem packet440_ok (i o : Bool) : agrees 16 2 4 0 i o (packet440 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet440_ok
theorem packet441_ok (i o : Bool) : agrees 16 2 4 1 i o (packet441 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet441_ok
theorem packet442_ok (i o : Bool) : agrees 16 2 4 2 i o (packet442 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet442_ok
end Alias29.PairLite
