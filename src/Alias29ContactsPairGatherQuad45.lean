import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet450 := gatherRead (eval% gatherCached 16 2 5 0)
def packet451 := gatherRead (eval% gatherCached 16 2 5 1)
theorem packet450_ok (i o : Bool) : agrees 16 2 5 0 i o (packet450 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet450_ok
theorem packet451_ok (i o : Bool) : agrees 16 2 5 1 i o (packet451 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet451_ok
end Alias29.PairLite
