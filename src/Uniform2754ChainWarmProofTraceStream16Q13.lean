import Uniform2754ChainWarmProofTraceStream16Q13S5
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [205981836386610780070926164819252582625,26157836642831838862185913536406501391,783459290083098544071061172832575963,4487514720440159368370157967853437,12304071056747428220683681040135,20258923096798823010581136581,19477294618010543265205398,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 14).map (gross (eligible (s.state 6)) 13) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 14).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
