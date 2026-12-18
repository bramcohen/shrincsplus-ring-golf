import Uniform2754ChainWarmProofTraceStream64Q12S5
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [7929893983825614610415882007070634622,978934276527943816457185526598596529,28704778485606485233773170420735409,151445130516979767898447574054632,375841593677229002617755518674,480869131648655742876610115,0,0,0,0,0,0,0]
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
