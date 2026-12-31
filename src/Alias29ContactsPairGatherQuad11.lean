import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet110 := gatherRead (eval% gatherData 16 1 1 0)
def packet111 := gatherRead (eval% gatherData 16 1 1 1)
def packet112 := gatherRead (eval% gatherData 16 1 1 2)
def packet113 := gatherRead (eval% gatherData 16 1 1 3)
def packet114 := gatherRead (eval% gatherData 16 1 1 4)
def packet115 := gatherRead (eval% gatherData 16 1 1 5)
theorem packet110_ok (i o : Bool) : agrees 16 1 1 0 i o (packet110 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet110_ok
theorem packet111_ok (i o : Bool) : agrees 16 1 1 1 i o (packet111 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet111_ok
theorem packet112_ok (i o : Bool) : agrees 16 1 1 2 i o (packet112 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet112_ok
theorem packet113_ok (i o : Bool) : agrees 16 1 1 3 i o (packet113 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet113_ok
theorem packet114_ok (i o : Bool) : agrees 16 1 1 4 i o (packet114 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet114_ok
theorem packet115_ok (i o : Bool) : agrees 16 1 1 5 i o (packet115 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet115_ok
end Alias29.PairLite
