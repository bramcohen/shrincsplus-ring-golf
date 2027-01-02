import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet220 := gatherRead (eval% gatherData 32 1 2 0)
def packet221 := gatherRead (eval% gatherData 32 1 2 1)
def packet222 := gatherRead (eval% gatherData 32 1 2 2)
def packet223 := gatherRead (eval% gatherData 32 1 2 3)
def packet224 := gatherRead (eval% gatherData 32 1 2 4)
theorem packet220_ok (i o : Bool) : agrees 32 1 2 0 i o (packet220 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet220_ok
theorem packet221_ok (i o : Bool) : agrees 32 1 2 1 i o (packet221 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet221_ok
theorem packet222_ok (i o : Bool) : agrees 32 1 2 2 i o (packet222 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet222_ok
theorem packet223_ok (i o : Bool) : agrees 32 1 2 3 i o (packet223 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet223_ok
theorem packet224_ok (i o : Bool) : agrees 32 1 2 4 i o (packet224 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet224_ok
end Alias29.PairLite
