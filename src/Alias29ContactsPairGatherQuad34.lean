import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet340 := gatherRead (eval% gatherCached 64 1 4 0)
def packet341 := gatherRead (eval% gatherCached 64 1 4 1)
def packet342 := gatherRead (eval% gatherCached 64 1 4 2)
theorem packet340_ok (i o : Bool) : agrees 64 1 4 0 i o (packet340 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet340_ok
theorem packet341_ok (i o : Bool) : agrees 64 1 4 1 i o (packet341 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet341_ok
theorem packet342_ok (i o : Bool) : agrees 64 1 4 2 i o (packet342 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet342_ok
end Alias29.PairLite
