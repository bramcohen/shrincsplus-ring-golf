import Uniform2754ChainWarmProofTraceStream16Q19S5
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "$1t)EmDYn'EsLlU&$,z;d~2Bk>m{:0_2cUn%X6-q,r~Q1K^6ES{&|Rtn^?mPU%~E7g8@NmlSb[3]px[Ut~/zV<Q/J?,SLh<<s@i~&,G@)/I[])@|oO=R~Mv8<B#.ije$d|l~~~~~~~~~~~~~"
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 20).map (gross (eligible (s.state 6)) 19) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 20).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
