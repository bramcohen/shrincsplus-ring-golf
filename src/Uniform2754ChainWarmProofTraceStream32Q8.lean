import Uniform2754ChainWarmProofTraceStream32Q8S5
namespace WarmCore.Intake.Light.Stream.Stream32Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [5240709554296766741730290409754704390,569865559452837255754119072549704706,15198143933307035499388445139665821,51415163641454470791805317717994,73782246065303058030673130413,53220574508407096310108296,0,0,0]
def wild := [29527607983118896736160644,44688982756587410985493863,41769636954036614464104057,24112557522271973780521583,16526509697261322230624180,2645749388048725047270828,23488375397770456078840,5208826751043471783,476940906227023]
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
