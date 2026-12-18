import Uniform2754ChainWarmProofTraceStream32Q9S5
namespace WarmCore.Intake.Light.Stream.Stream32Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [8595720730909672330841732794198485574,967629374411680827895373485274008938,26481975645687478682974768759951275,102630757610412948622121758063952,174897468592251059925274575419,159625022831519359154878926,0,0,0,0]
def wild := [55514690619376784211009645,70178497877457090867613713,26372807364083686579899232,31830852075521323820901434,14426555866223508548590474,4607264242497239315978930,91491738909250433891319,30272848400812552819,5517667581114358,428329289659]
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 10).map (gross (eligible (s.state 6)) 9) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 10).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
