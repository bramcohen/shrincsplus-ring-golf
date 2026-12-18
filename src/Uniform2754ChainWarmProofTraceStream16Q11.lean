import Uniform2754ChainWarmProofTraceStream16Q11S5
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [93743807838180543099268982981068085292,11247475782471158191009877339961950650,322807850123950752104242721539576441,1557555227911245421524165780517526,3474930321685887806553850510103,4503526290484424757674609040,3026358950412465247464911,0,0,0,0,0]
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
