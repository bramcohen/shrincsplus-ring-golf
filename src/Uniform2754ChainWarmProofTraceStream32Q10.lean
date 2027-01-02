import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q10S5
namespace WarmCore.Intake.Light.Stream.Stream32Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "$#EU%dkNx|m+TwYHe:Sw~-Q&)L2c&PFBCf:Hxcou~=RP?Cde8Z_P_F()z'R~-FavE11W2w3[]1NiY~$ok/9nUQl-2N7{X8~3QQ(Qk]d>q:L2|~~~~~"
def wild : List Nat := eval% b90List "%=eq87Znv%51`A~%KlB&Sulz2%.:u~$O]8*,YrH$[}02~x<TQvS/(@i]+A~b%+S4M#XqzhHh~2g%z;QH6P-E?h~$&Y6q^e&>^#F=~&bsvw?%3ROl~+BA@R{hpy~T,1&&%R~Fvp3E*"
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
