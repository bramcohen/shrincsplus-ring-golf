import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet300 := gatherRead (eval% gatherCached 64 1 0 0)
def packet301 := gatherRead (eval% gatherCached 64 1 0 1)
def packet302 := gatherRead (eval% gatherCached 64 1 0 2)
def packet303 := gatherRead (eval% gatherCached 64 1 0 3)
def packet304 := gatherRead (eval% gatherCached 64 1 0 4)
def packet305 := gatherRead (eval% gatherCached 64 1 0 5)
def packet306 := gatherRead (eval% gatherCached 64 1 0 6)
theorem packet300_ok (i o : Bool) : agrees 64 1 0 0 i o (packet300 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet300_ok
theorem packet301_ok (i o : Bool) : agrees 64 1 0 1 i o (packet301 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet301_ok
theorem packet302_ok (i o : Bool) : agrees 64 1 0 2 i o (packet302 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet302_ok
theorem packet303_ok (i o : Bool) : agrees 64 1 0 3 i o (packet303 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet303_ok
theorem packet304_ok (i o : Bool) : agrees 64 1 0 4 i o (packet304 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet304_ok
theorem packet305_ok (i o : Bool) : agrees 64 1 0 5 i o (packet305 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet305_ok
theorem packet306_ok (i o : Bool) : agrees 64 1 0 6 i o (packet306 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet306_ok
end Alias29.PairLite
