import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet030 := gatherRead (eval% gatherData 16 0 3 0)
def packet031 := gatherRead (eval% gatherData 16 0 3 1)
def packet032 := gatherRead (eval% gatherData 16 0 3 2)
def packet033 := gatherRead (eval% gatherData 16 0 3 3)
theorem packet030_ok (i o : Bool) : agrees 16 0 3 0 i o (packet030 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet030_ok
theorem packet031_ok (i o : Bool) : agrees 16 0 3 1 i o (packet031 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet031_ok
theorem packet032_ok (i o : Bool) : agrees 16 0 3 2 i o (packet032 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet032_ok
theorem packet033_ok (i o : Bool) : agrees 16 0 3 3 i o (packet033 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet033_ok
end Alias29.PairLite
