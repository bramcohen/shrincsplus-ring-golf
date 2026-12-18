import Uniform2754ChainWarmProofTraceStream32Q13S5
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [44937118089360556692000252774237596093,5704335149798262382489197053456552315,170809309342177090405571936232809304,977745632702344893829753786769999,2679031667072190669006488582770,4396248457605833899800657618,2782405506950325039566326,0,0,0,0,0,0,0]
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
