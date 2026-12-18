import Uniform2754ChainWarmProofTraceStream64Q8S5
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [1382460170433647181470005500585919573,150283037986778496277254817772817150,4007305768654259409176810605035674,13549391653907361008735401907989,19249436640745009517634911288,0,0,0,0]
def wild := [2082703525792241171795602988,1372991363120345585659523335,1304277446004234278429998727,757698787547495016848092363,190275294953196007664095418,14709008267726714232548419,6181699430261983279796,1371537030788512404,126560258694127]
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 9).map (gross (eligible (s.state 6)) 8) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 9).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
