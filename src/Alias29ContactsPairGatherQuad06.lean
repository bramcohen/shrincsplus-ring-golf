import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet060 := gatherRead (eval% gatherData 16 0 6 0)
theorem packet060_ok (i o : Bool) : agrees 16 0 6 0 i o (packet060 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet060_ok
end Alias29.PairLite
