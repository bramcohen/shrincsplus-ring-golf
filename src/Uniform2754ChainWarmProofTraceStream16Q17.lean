import Uniform2754ChainWarmProofTraceStream16Q17S5
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [788195148567185530307149328099028732425,110470156119264247524510332949900538159,3567524774254135157626590967377135319,26507611237264056852858295860319641,98834658282038004562447667162889,230110142755969606803083356972,337270147192509623777177576,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 18).map (gross (eligible (s.state 6)) 17) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 18).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
