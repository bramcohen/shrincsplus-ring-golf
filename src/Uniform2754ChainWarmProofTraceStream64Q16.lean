import Uniform2754ChainWarmProofTraceStream64Q16S5
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [31404575770186809284735053922184293121,4298810886966157817265037381229277292,136330109588635188067302337064650017,955673556151002772121393729781959,3326085428606268942419130923924,6497974458525010092774275559,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 17).map (gross (eligible (s.state 6)) 16) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 17).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
