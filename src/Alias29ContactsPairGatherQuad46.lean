import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet460 := gatherRead (eval% gatherCached 16 2 6 0)
theorem packet460_ok (i o : Bool) : agrees 16 2 6 0 i o (packet460 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet460_ok
end Alias29.PairLite
