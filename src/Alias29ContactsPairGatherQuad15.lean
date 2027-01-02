import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet150 := gatherRead (eval% gatherData 16 1 5 0)
def packet151 := gatherRead (eval% gatherData 16 1 5 1)
theorem packet150_ok (i o : Bool) : agrees 16 1 5 0 i o (packet150 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet150_ok
theorem packet151_ok (i o : Bool) : agrees 16 1 5 1 i o (packet151 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet151_ok
end Alias29.PairLite
