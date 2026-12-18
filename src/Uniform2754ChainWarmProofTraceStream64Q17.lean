import Uniform2754ChainWarmProofTraceStream64Q17S5
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [42664205007447949845246385386063853663,5976422762979309149466607406422626557,192935943981014182850749322358044606,1432402834131897277246291710736381,5332556085407615946119931325384,11088598458858554445421134844,0,0,0,0,0,0,0,0,0,0,0,0]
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
