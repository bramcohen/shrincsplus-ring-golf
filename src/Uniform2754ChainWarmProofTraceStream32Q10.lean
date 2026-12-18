import Uniform2754ChainWarmProofTraceStream32Q10S5
namespace WarmCore.Intake.Light.Stream.Stream32Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [13566146664614084951920182639552745703,1577718308934848547977343863588023131,44240921895533863842333156973621007,192649850919497394916951250730564,379275261037531947050100019491,419834836553922132155370538,0,0,0,0,0]
def wild := [58387154451127424930260830,62361523930967815249099251,38025164906259456146456085,23804260414410830089953450,17517205087867942754918198,4446799305977448610117988,293734413197967913455176,128967637753563468732,35936214809750725,26094673851527,212107056667]
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 11).map (gross (eligible (s.state 6)) 10) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 11).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
