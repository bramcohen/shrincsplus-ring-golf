import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q9S5
namespace WarmCore.Intake.Light.Stream.Stream16Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "&O>O95I7#[iTPBseFf5:~Fy9Mg{3X95JU{s8]}p[~z0sHVX.E%gXzZdfxRr~AFrH{BWpS=U@*zPuB~'M,70KzG<fhA8SGv~E*CnprX6932H_B~~~~"
def wild : List Nat := eval% b90List "c0K]%Z^sg]}L&~z@3<k=zTrW^'y~X,o<Z[Z={=M+f~Hf:+|TGGK_c;8~<6<0tOu`F0)7c~/OI'0s/hD=YjX~$^`d'+%_T0+6{~'@d1F+|Gg|Z~)9kFJNgBP~&oo6<[y"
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
