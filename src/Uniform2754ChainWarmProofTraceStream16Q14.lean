import Uniform2754ChainWarmProofTraceStream16Q14S5
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [295485326226134433652222701745045986110,38525951877255631944808967688585555489,1177139315226818848518525479059577349,7257380561830958338107091354554791,21718154249149115236750652890574,39503061800848502467523576596,44993136948613124122216779,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 15).map (gross (eligible (s.state 6)) 14) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 15).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
