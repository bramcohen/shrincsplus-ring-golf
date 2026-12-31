import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet410 := gatherRead (eval% gatherCached 16 2 1 0)
def packet411 := gatherRead (eval% gatherCached 16 2 1 1)
def packet412 := gatherRead (eval% gatherCached 16 2 1 2)
def packet413 := gatherRead (eval% gatherCached 16 2 1 3)
def packet414 := gatherRead (eval% gatherCached 16 2 1 4)
def packet415 := gatherRead (eval% gatherCached 16 2 1 5)
theorem packet410_ok (i o : Bool) : agrees 16 2 1 0 i o (packet410 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet410_ok
theorem packet411_ok (i o : Bool) : agrees 16 2 1 1 i o (packet411 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet411_ok
theorem packet412_ok (i o : Bool) : agrees 16 2 1 2 i o (packet412 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet412_ok
theorem packet413_ok (i o : Bool) : agrees 16 2 1 3 i o (packet413 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet413_ok
theorem packet414_ok (i o : Bool) : agrees 16 2 1 4 i o (packet414 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet414_ok
theorem packet415_ok (i o : Bool) : agrees 16 2 1 5 i o (packet415 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet415_ok
end Alias29.PairLite
