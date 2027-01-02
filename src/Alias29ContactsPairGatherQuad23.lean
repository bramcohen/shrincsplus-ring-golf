import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet230 := gatherRead (eval% gatherData 32 1 3 0)
def packet231 := gatherRead (eval% gatherData 32 1 3 1)
def packet232 := gatherRead (eval% gatherData 32 1 3 2)
def packet233 := gatherRead (eval% gatherData 32 1 3 3)
theorem packet230_ok (i o : Bool) : agrees 32 1 3 0 i o (packet230 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet230_ok
theorem packet231_ok (i o : Bool) : agrees 32 1 3 1 i o (packet231 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet231_ok
theorem packet232_ok (i o : Bool) : agrees 32 1 3 2 i o (packet232 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet232_ok
theorem packet233_ok (i o : Bool) : agrees 32 1 3 3 i o (packet233 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet233_ok
end Alias29.PairLite
