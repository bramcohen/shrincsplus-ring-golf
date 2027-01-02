import Uniform2754ChainWarmProofTraceStream64Q16S5
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "%@7qphE_Hc]DRF^:Fg`8~?]_I;}n[tIS}szfJ9}v~ug3WME^qRQ9CF9s41]~VV^'|Zjo%rTjlQKN}~30v.2C:*iyI@dQ_1~%o]H]JSaokJ&T5J~~~~~~~~~~~"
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
