import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q8S5
namespace WarmCore.Intake.Light.Stream.Stream32Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "NbkZ/*WTRUxMHU0M+=4~'^4<Jj$xa%atH.9Ruz[~/$f2{qBFN^xzE@E{gK~&@=C(x;E?pF+LGXWU~IdM1Y{f]*{jHWCC~%INF^w>jZIM61e~~~"
def wild : List Nat := eval% b90List "$BTvQN2)t1T'e5~%%x/t6LAC}NnZ;~$u.4;1|`h;XU+f~$+[`LBuDTSlJRa~gv/CROXU5<l[.~.dDE6<`M,^Ir}~+M<EMC}a]'1M~2r4<;`s85C~.ja0nDaO"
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
