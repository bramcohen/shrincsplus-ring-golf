import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q10S5
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "@cs;PBN&>AyID9_1F4u~&B'{W`3;yMl3$5w`,+Y~+A9@?yqXKC&xj@2:6k~&81S?hRT'f[$d4aZ1~V1)Q1xD,OAuQv2_~&8bz=d<GM5$@wg~~~~~"
def wild : List Nat := eval% b90List "s$2CAS^5CqvFvx~r[;9qX[9nDjL5#~XvbGigIvlAc%_f~HpQ&VB7NAN.<ud~1>GJAY'35k]#o[~$iit/uDP`mnP&s~?Jv;{Hgs;za%~$)GR.9dij9N~%DdS%7mqZ~1^,%}<Y~,qXh$;"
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
