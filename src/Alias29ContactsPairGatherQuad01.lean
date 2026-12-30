import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet010 := gatherRead (eval% gatherData 16 0 1 0)
def packet011 := gatherRead (eval% gatherData 16 0 1 1)
def packet012 := gatherRead (eval% gatherData 16 0 1 2)
def packet013 := gatherRead (eval% gatherData 16 0 1 3)
def packet014 := gatherRead (eval% gatherData 16 0 1 4)
def packet015 := gatherRead (eval% gatherData 16 0 1 5)
theorem packet010_ok (i o : Bool) : agrees 16 0 1 0 i o (packet010 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet010_ok
theorem packet011_ok (i o : Bool) : agrees 16 0 1 1 i o (packet011 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet011_ok
theorem packet012_ok (i o : Bool) : agrees 16 0 1 2 i o (packet012 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet012_ok
theorem packet013_ok (i o : Bool) : agrees 16 0 1 3 i o (packet013 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet013_ok
theorem packet014_ok (i o : Bool) : agrees 16 0 1 4 i o (packet014 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet014_ok
theorem packet015_ok (i o : Bool) : agrees 16 0 1 5 i o (packet015 i o) := by
  cases i <;> cases o <;> decide +kernel
#print axioms packet015_ok
end Alias29.PairLite
