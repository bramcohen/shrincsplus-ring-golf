import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet560 := gatherRead (eval% gatherCached 16 9 6 0)
theorem packet560_ok (i o : Bool) : agrees 16 9 6 0 i o (packet560 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet560_ok
end Alias29.PairLite
