import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet530 := gatherRead (eval% gatherCached 16 9 3 0)
def packet531 := gatherRead (eval% gatherCached 16 9 3 1)
def packet532 := gatherRead (eval% gatherCached 16 9 3 2)
def packet533 := gatherRead (eval% gatherCached 16 9 3 3)
theorem packet530_ok (i o : Bool) : agrees 16 9 3 0 i o (packet530 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet530_ok
theorem packet531_ok (i o : Bool) : agrees 16 9 3 1 i o (packet531 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet531_ok
theorem packet532_ok (i o : Bool) : agrees 16 9 3 2 i o (packet532 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet532_ok
theorem packet533_ok (i o : Bool) : agrees 16 9 3 3 i o (packet533 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet533_ok
end Alias29.PairLite
