import Alias29ContactsPairGatherPool50
import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
namespace Trial50
def packet500 := gatherRead (eval% gatherData 16 9 0 0)
def packet501 := gatherRead (eval% gatherData 16 9 0 1)
def packet502 := gatherRead (eval% gatherData 16 9 0 2)
def packet503 := gatherRead (eval% gatherData 16 9 0 3)
def packet504 := gatherRead (eval% gatherData 16 9 0 4)
def packet505 := gatherRead (eval% gatherData 16 9 0 5)
def packet506 := gatherRead (eval% gatherData 16 9 0 6)
end Trial50
theorem samepacket500 (i o : Bool) : Trial50.packet500 i o = packet500 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket500
theorem samepacket501 (i o : Bool) : Trial50.packet501 i o = packet501 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket501
theorem samepacket502 (i o : Bool) : Trial50.packet502 i o = packet502 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket502
theorem samepacket503 (i o : Bool) : Trial50.packet503 i o = packet503 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket503
theorem samepacket504 (i o : Bool) : Trial50.packet504 i o = packet504 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket504
theorem samepacket505 (i o : Bool) : Trial50.packet505 i o = packet505 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket505
theorem samepacket506 (i o : Bool) : Trial50.packet506 i o = packet506 i o := by
  cases i <;> cases o <;> rfl
#print axioms samepacket506
end Alias29.PairLite
