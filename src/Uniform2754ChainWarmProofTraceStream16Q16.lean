import Uniform2754ChainWarmProofTraceStream16Q16S5
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [576910710314671043203535128645530897337,79013941461045636352197390840550999793,2506686780318666111430560621770686429,17586656115174820921664231553139611,61302254000220794401855410846542,132401535076868890791229682040,180654897322280997195798082,0,0,0,0,0,0,0,0,0,0]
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
