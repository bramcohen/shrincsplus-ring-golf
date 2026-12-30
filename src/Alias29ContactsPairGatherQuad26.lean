import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet260 := gatherRead (eval% gatherData 32 1 6 0)
theorem packet260_ok (i o : Bool) : agrees 32 1 6 0 i o (packet260 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet260_ok
end Alias29.PairLite
