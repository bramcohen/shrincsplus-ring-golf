import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet200 := gatherRead (eval% gatherCached 32 1 0 0)
def packet201 := gatherRead (eval% gatherCached 32 1 0 1)
def packet202 := gatherRead (eval% gatherCached 32 1 0 2)
def packet203 := gatherRead (eval% gatherCached 32 1 0 3)
def packet204 := gatherRead (eval% gatherCached 32 1 0 4)
def packet205 := gatherRead (eval% gatherCached 32 1 0 5)
def packet206 := gatherRead (eval% gatherCached 32 1 0 6)
theorem packet200_ok (i o : Bool) : agrees 32 1 0 0 i o (packet200 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet200_ok
theorem packet201_ok (i o : Bool) : agrees 32 1 0 1 i o (packet201 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet201_ok
theorem packet202_ok (i o : Bool) : agrees 32 1 0 2 i o (packet202 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet202_ok
theorem packet203_ok (i o : Bool) : agrees 32 1 0 3 i o (packet203 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet203_ok
theorem packet204_ok (i o : Bool) : agrees 32 1 0 4 i o (packet204 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet204_ok
theorem packet205_ok (i o : Bool) : agrees 32 1 0 5 i o (packet205 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet205_ok
theorem packet206_ok (i o : Bool) : agrees 32 1 0 6 i o (packet206 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet206_ok
end Alias29.PairLite
