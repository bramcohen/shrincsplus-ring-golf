import Uniform2754ChainWarmProofTraceStream16Q8S5
namespace WarmCore.Intake.Light.Stream.Stream16Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [22930077973244463283896338524031210031,2494573903293788189961499976113419121,66549176798642190831269766668225071,225332640356244378681348942135824,323714188210376668546729467495,243352611969404431707362412,0,0,0]
def wild := [3582158070544183345766021,3829556351282706791792327,3217933379476110624301368,11171706487294876575713165,5377739191434711648497467,1921412774582192903448330,103211464672794561971723,22907306892256528700,2098955796055135]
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
