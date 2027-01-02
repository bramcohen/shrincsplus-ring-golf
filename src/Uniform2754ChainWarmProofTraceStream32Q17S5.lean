import Uniform2754ChainWarmProofTraceStream32Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$qYwv,yB=<F,4>*/]5t,%/~;5OD(BMVgR@w|9Br4d#DR~g^N]U|#%>IJ]JUaPRUzf~P&9gKQ+8^+dLb:z]`8x~2YLre?:QVg[jh/TN5[~&%04QC@+5HI.M0&/%~JN;iSbd,u:JjUWh~&BqT0PA#6[pj0%~~~~~~~~~~"
def low5 : List Nat := eval% b90List "6Eza*lJO7pH^z`~4M%eF'/WVl`;4l~8]'X<m@VBA}Q@&~/:`/RbY;qVjRUO~,KcM/Wjc,F0qTd~&mW$0&L]fFUK^j~eY7,^*&>3SkeO~ERH)|u+/,<rz~%]m]P?ILd2g~1R2LhP*}*~~~~~~~~"
def wild6 : List Nat := eval% b90List "E[l{NHNv=V|}b0[~*3aLRZm7fLp'[E5~U^.V'0*$'Q]lS1~0%ny>;J+9%#v8O~,QB^,tTrMh.uc8~&n;gE/&i]CCBvD~e_yy&|6ELFri|~EtL5}O+(bW4v~''W=pSx]0Eu~&?(N(}u*BG~&#Qn|(sI&~7EYt;F&~$*%se]~'&B<~/(~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
