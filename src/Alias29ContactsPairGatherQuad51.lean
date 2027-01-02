import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet510 := gatherRead (eval% gatherCached 16 9 1 0)
def packet511 := gatherRead (eval% gatherCached 16 9 1 1)
def packet512 := gatherRead (eval% gatherCached 16 9 1 2)
def packet513 := gatherRead (eval% gatherCached 16 9 1 3)
def packet514 := gatherRead (eval% gatherCached 16 9 1 4)
def packet515 := gatherRead (eval% gatherCached 16 9 1 5)
theorem packet510_ok (i o : Bool) : agrees 16 9 1 0 i o (packet510 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet510_ok
theorem packet511_ok (i o : Bool) : agrees 16 9 1 1 i o (packet511 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet511_ok
theorem packet512_ok (i o : Bool) : agrees 16 9 1 2 i o (packet512 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet512_ok
theorem packet513_ok (i o : Bool) : agrees 16 9 1 3 i o (packet513 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet513_ok
theorem packet514_ok (i o : Bool) : agrees 16 9 1 4 i o (packet514 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet514_ok
theorem packet515_ok (i o : Bool) : agrees 16 9 1 5 i o (packet515 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet515_ok
end Alias29.PairLite
