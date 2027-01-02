import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet320 := gatherRead (eval% gatherCached 64 1 2 0)
def packet321 := gatherRead (eval% gatherCached 64 1 2 1)
def packet322 := gatherRead (eval% gatherCached 64 1 2 2)
def packet323 := gatherRead (eval% gatherCached 64 1 2 3)
def packet324 := gatherRead (eval% gatherCached 64 1 2 4)
theorem packet320_ok (i o : Bool) : agrees 64 1 2 0 i o (packet320 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet320_ok
theorem packet321_ok (i o : Bool) : agrees 64 1 2 1 i o (packet321 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet321_ok
theorem packet322_ok (i o : Bool) : agrees 64 1 2 2 i o (packet322 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet322_ok
theorem packet323_ok (i o : Bool) : agrees 64 1 2 3 i o (packet323 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet323_ok
theorem packet324_ok (i o : Bool) : agrees 64 1 2 4 i o (packet324 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet324_ok
end Alias29.PairLite
