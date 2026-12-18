import Uniform2754ChainWarmProofTraceStream32Q12S5
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [30880653253644169916090673336112183742,3812995004270230681394576496028072839,111821373403979276515774512453422044,590174228807799681367695239006747,1467360727473687630770976622599,2152066907640614453156604344,0,0,0,0,0,0,0]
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
