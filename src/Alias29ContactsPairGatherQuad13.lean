import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet130 := gatherRead (eval% gatherData 16 1 3 0)
def packet131 := gatherRead (eval% gatherData 16 1 3 1)
def packet132 := gatherRead (eval% gatherData 16 1 3 2)
def packet133 := gatherRead (eval% gatherData 16 1 3 3)
theorem packet130_ok (i o : Bool) : agrees 16 1 3 0 i o (packet130 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet130_ok
theorem packet131_ok (i o : Bool) : agrees 16 1 3 1 i o (packet131 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet131_ok
theorem packet132_ok (i o : Bool) : agrees 16 1 3 2 i o (packet132 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet132_ok
theorem packet133_ok (i o : Bool) : agrees 16 1 3 3 i o (packet133 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet133_ok
end Alias29.PairLite
