import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet550 := gatherRead (eval% gatherCached 16 9 5 0)
def packet551 := gatherRead (eval% gatherCached 16 9 5 1)
theorem packet550_ok (i o : Bool) : agrees 16 9 5 0 i o (packet550 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet550_ok
theorem packet551_ok (i o : Bool) : agrees 16 9 5 1 i o (packet551 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet551_ok
end Alias29.PairLite
