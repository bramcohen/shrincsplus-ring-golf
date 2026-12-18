import Uniform2754ChainWarmProofTraceStream32Q11S5
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [20742535413842276323392615626843081849,2487654477142164742969878795880488798,71378119863630624213997422874440544,344157829547664054390492123193874,767243766537296581287145614449,985929281730288337624016769,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 12).map (gross (eligible (s.state 6)) 11) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 12).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
