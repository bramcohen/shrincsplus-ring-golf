import Uniform2754ChainWarmProofTraceStream64Q9S5
namespace WarmCore.Intake.Light.Stream.Stream64Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [2248670316414911579113674757122774019,253069016075779241956700494394660166,6924864707381817467525109576829166,26824885876086009983908852810254,45350487490011160934230044390,0,0,0,0,0]
def wild := [1633839174379808424615514270,1416986788515152847728730502,1292044589373813841059065312,675205448513045706816451538,347478689262530389960947515,42888954535713933153570443,23883385817530909029164,7904130716530625157,1447024256150536,115252007323]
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
