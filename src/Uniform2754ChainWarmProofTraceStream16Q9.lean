import Uniform2754ChainWarmProofTraceStream16Q9S5
namespace WarmCore.Intake.Light.Stream.Stream16Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [38088908468419431718418682517651625118,4289672992496336317641940099161338966,117432386956425156910105683359149445,455476767305034098845611347597397,776897728375261887680380704100,727228081309130114680321532,0,0,0,0]
def wild := [15347942815257770250387621,21072365560174912211409053,12870793613921541618226060,9072729923457902785638994,5978475679381814027143856,2837382057147840448975662,407037078800808926266792,134785456073307340967,24583371829746487,1908820082468]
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
