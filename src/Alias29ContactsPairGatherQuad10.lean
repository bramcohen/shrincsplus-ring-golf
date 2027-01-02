import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet100 := gatherRead (eval% gatherCached 16 1 0 0)
def packet101 := gatherRead (eval% gatherCached 16 1 0 1)
def packet102 := gatherRead (eval% gatherCached 16 1 0 2)
def packet103 := gatherRead (eval% gatherCached 16 1 0 3)
def packet104 := gatherRead (eval% gatherCached 16 1 0 4)
def packet105 := gatherRead (eval% gatherCached 16 1 0 5)
def packet106 := gatherRead (eval% gatherCached 16 1 0 6)
theorem packet100_ok (i o : Bool) : agrees 16 1 0 0 i o (packet100 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet100_ok
theorem packet101_ok (i o : Bool) : agrees 16 1 0 1 i o (packet101 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet101_ok
theorem packet102_ok (i o : Bool) : agrees 16 1 0 2 i o (packet102 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet102_ok
theorem packet103_ok (i o : Bool) : agrees 16 1 0 3 i o (packet103 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet103_ok
theorem packet104_ok (i o : Bool) : agrees 16 1 0 4 i o (packet104 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet104_ok
theorem packet105_ok (i o : Bool) : agrees 16 1 0 5 i o (packet105 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet105_ok
theorem packet106_ok (i o : Bool) : agrees 16 1 0 6 i o (packet106 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet106_ok
end Alias29.PairLite
