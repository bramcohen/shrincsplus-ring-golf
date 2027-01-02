import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet140 := gatherRead (eval% gatherData 16 1 4 0)
def packet141 := gatherRead (eval% gatherData 16 1 4 1)
def packet142 := gatherRead (eval% gatherData 16 1 4 2)
theorem packet140_ok (i o : Bool) : agrees 16 1 4 0 i o (packet140 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet140_ok
theorem packet141_ok (i o : Bool) : agrees 16 1 4 1 i o (packet141 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet141_ok
theorem packet142_ok (i o : Bool) : agrees 16 1 4 2 i o (packet142 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet142_ok
end Alias29.PairLite
