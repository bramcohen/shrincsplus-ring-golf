import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet500 := gatherRead (eval% gatherCached 16 9 0 0)
def packet501 := gatherRead (eval% gatherCached 16 9 0 1)
def packet502 := gatherRead (eval% gatherCached 16 9 0 2)
def packet503 := gatherRead (eval% gatherCached 16 9 0 3)
def packet504 := gatherRead (eval% gatherCached 16 9 0 4)
def packet505 := gatherRead (eval% gatherCached 16 9 0 5)
def packet506 := gatherRead (eval% gatherCached 16 9 0 6)
theorem packet500_ok (i o : Bool) : agrees 16 9 0 0 i o (packet500 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet500_ok
theorem packet501_ok (i o : Bool) : agrees 16 9 0 1 i o (packet501 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet501_ok
theorem packet502_ok (i o : Bool) : agrees 16 9 0 2 i o (packet502 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet502_ok
theorem packet503_ok (i o : Bool) : agrees 16 9 0 3 i o (packet503 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet503_ok
theorem packet504_ok (i o : Bool) : agrees 16 9 0 4 i o (packet504 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet504_ok
theorem packet505_ok (i o : Bool) : agrees 16 9 0 5 i o (packet505 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet505_ok
theorem packet506_ok (i o : Bool) : agrees 16 9 0 6 i o (packet506 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet506_ok
end Alias29.PairLite
