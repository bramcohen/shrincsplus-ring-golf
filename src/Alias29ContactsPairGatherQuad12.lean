import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet120 := gatherRead (eval% gatherData 16 1 2 0)
def packet121 := gatherRead (eval% gatherData 16 1 2 1)
def packet122 := gatherRead (eval% gatherData 16 1 2 2)
def packet123 := gatherRead (eval% gatherData 16 1 2 3)
def packet124 := gatherRead (eval% gatherData 16 1 2 4)
theorem packet120_ok (i o : Bool) : agrees 16 1 2 0 i o (packet120 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet120_ok
theorem packet121_ok (i o : Bool) : agrees 16 1 2 1 i o (packet121 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet121_ok
theorem packet122_ok (i o : Bool) : agrees 16 1 2 2 i o (packet122 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet122_ok
theorem packet123_ok (i o : Bool) : agrees 16 1 2 3 i o (packet123 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet123_ok
theorem packet124_ok (i o : Bool) : agrees 16 1 2 4 i o (packet124 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet124_ok
end Alias29.PairLite
