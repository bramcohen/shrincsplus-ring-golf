import Uniform2754ChainWarmProofTraceStream16Q12S5
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [140634986363374850339159188712567494238,17372066374388284764394694575226487570,509589971514959722406687506029152456,2691324353407107869747636910608048,6696238012721621506676168205887,9856646474325724948722497862,8526433702432125931723984,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 13).map (gross (eligible (s.state 6)) 12) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 13).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
