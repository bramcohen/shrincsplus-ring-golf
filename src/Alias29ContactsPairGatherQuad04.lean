import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet040 := gatherRead (eval% gatherData 16 0 4 0)
def packet041 := gatherRead (eval% gatherData 16 0 4 1)
def packet042 := gatherRead (eval% gatherData 16 0 4 2)
theorem packet040_ok (i o : Bool) : agrees 16 0 4 0 i o (packet040 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet040_ok
theorem packet041_ok (i o : Bool) : agrees 16 0 4 1 i o (packet041 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet041_ok
theorem packet042_ok (i o : Bool) : agrees 16 0 4 2 i o (packet042 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet042_ok
end Alias29.PairLite
