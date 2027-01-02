import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet420 := gatherRead (eval% gatherCached 16 2 2 0)
def packet421 := gatherRead (eval% gatherCached 16 2 2 1)
def packet422 := gatherRead (eval% gatherCached 16 2 2 2)
def packet423 := gatherRead (eval% gatherCached 16 2 2 3)
def packet424 := gatherRead (eval% gatherCached 16 2 2 4)
theorem packet420_ok (i o : Bool) : agrees 16 2 2 0 i o (packet420 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet420_ok
theorem packet421_ok (i o : Bool) : agrees 16 2 2 1 i o (packet421 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet421_ok
theorem packet422_ok (i o : Bool) : agrees 16 2 2 2 i o (packet422 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet422_ok
theorem packet423_ok (i o : Bool) : agrees 16 2 2 3 i o (packet423 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet423_ok
theorem packet424_ok (i o : Bool) : agrees 16 2 2 4 i o (packet424 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet424_ok
end Alias29.PairLite
