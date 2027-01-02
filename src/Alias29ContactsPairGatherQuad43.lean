import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet430 := gatherRead (eval% gatherCached 16 2 3 0)
def packet431 := gatherRead (eval% gatherCached 16 2 3 1)
def packet432 := gatherRead (eval% gatherCached 16 2 3 2)
def packet433 := gatherRead (eval% gatherCached 16 2 3 3)
theorem packet430_ok (i o : Bool) : agrees 16 2 3 0 i o (packet430 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet430_ok
theorem packet431_ok (i o : Bool) : agrees 16 2 3 1 i o (packet431 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet431_ok
theorem packet432_ok (i o : Bool) : agrees 16 2 3 2 i o (packet432 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet432_ok
theorem packet433_ok (i o : Bool) : agrees 16 2 3 3 i o (packet433 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet433_ok
end Alias29.PairLite
