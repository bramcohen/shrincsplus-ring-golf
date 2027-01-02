import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet210 := gatherRead (eval% gatherData 32 1 1 0)
def packet211 := gatherRead (eval% gatherData 32 1 1 1)
def packet212 := gatherRead (eval% gatherData 32 1 1 2)
def packet213 := gatherRead (eval% gatherData 32 1 1 3)
def packet214 := gatherRead (eval% gatherData 32 1 1 4)
def packet215 := gatherRead (eval% gatherData 32 1 1 5)
theorem packet210_ok (i o : Bool) : agrees 32 1 1 0 i o (packet210 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet210_ok
theorem packet211_ok (i o : Bool) : agrees 32 1 1 1 i o (packet211 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet211_ok
theorem packet212_ok (i o : Bool) : agrees 32 1 1 2 i o (packet212 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet212_ok
theorem packet213_ok (i o : Bool) : agrees 32 1 1 3 i o (packet213 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet213_ok
theorem packet214_ok (i o : Bool) : agrees 32 1 1 4 i o (packet214 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet214_ok
theorem packet215_ok (i o : Bool) : agrees 32 1 1 5 i o (packet215 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet215_ok
end Alias29.PairLite
