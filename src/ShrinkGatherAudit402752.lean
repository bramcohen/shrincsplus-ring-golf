import Alias29ContactsPairGatherPool40
import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
namespace Trial40
def packet400 := gatherRead (eval% gatherData 16 2 0 0)
def packet401 := gatherRead (eval% gatherData 16 2 0 1)
def packet402 := gatherRead (eval% gatherData 16 2 0 2)
def packet403 := gatherRead (eval% gatherData 16 2 0 3)
def packet404 := gatherRead (eval% gatherData 16 2 0 4)
def packet405 := gatherRead (eval% gatherData 16 2 0 5)
def packet406 := gatherRead (eval% gatherData 16 2 0 6)
end Trial40
theorem samepacket400 (i o : Bool) : Trial40.packet400 i o = packet400 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket400
theorem samepacket401 (i o : Bool) : Trial40.packet401 i o = packet401 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket401
theorem samepacket402 (i o : Bool) : Trial40.packet402 i o = packet402 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket402
theorem samepacket403 (i o : Bool) : Trial40.packet403 i o = packet403 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket403
theorem samepacket404 (i o : Bool) : Trial40.packet404 i o = packet404 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket404
theorem samepacket405 (i o : Bool) : Trial40.packet405 i o = packet405 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket405
theorem samepacket406 (i o : Bool) : Trial40.packet406 i o = packet406 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket406
end Alias29.PairLite
