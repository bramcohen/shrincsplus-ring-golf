import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet400 := gatherRead (eval% gatherCached 16 2 0 0)
def packet401 := gatherRead (eval% gatherCached 16 2 0 1)
def packet402 := gatherRead (eval% gatherCached 16 2 0 2)
def packet403 := gatherRead (eval% gatherCached 16 2 0 3)
def packet404 := gatherRead (eval% gatherCached 16 2 0 4)
def packet405 := gatherRead (eval% gatherCached 16 2 0 5)
def packet406 := gatherRead (eval% gatherCached 16 2 0 6)
theorem packet400_ok (i o : Bool) : agrees 16 2 0 0 i o (packet400 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet400_ok
theorem packet401_ok (i o : Bool) : agrees 16 2 0 1 i o (packet401 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet401_ok
theorem packet402_ok (i o : Bool) : agrees 16 2 0 2 i o (packet402 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet402_ok
theorem packet403_ok (i o : Bool) : agrees 16 2 0 3 i o (packet403 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet403_ok
theorem packet404_ok (i o : Bool) : agrees 16 2 0 4 i o (packet404 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet404_ok
theorem packet405_ok (i o : Bool) : agrees 16 2 0 5 i o (packet405 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet405_ok
theorem packet406_ok (i o : Bool) : agrees 16 2 0 6 i o (packet406 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet406_ok
end Alias29.PairLite
