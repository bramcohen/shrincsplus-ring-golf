import Uniform2754ChainWarmProofTraceStream64Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "*Sc#$#rwKG&;tNyU>D=P;~wd(M6Nz(lB(Z1-=eLq|T~%Klsjhj:zH]dM[-mieL&~$1h8=|ZyS:0X*qL3meh~:H6$gYl8Y:h$7==;X~&+UQXD0@VPz_O]7i~8_%@|k}maE`.=Q~~~~~~"
def low5 : List Nat := eval% b90List "jZT(&GSQ)]5ett~a+miCy@ox:T6;W~_e//)dM^_-'0>s~Qo918GK-_1,`'^~9Ui%[or;UTnST4~%rSLzD@ZUE0i,O~$s5dS*$eIn>sM~,x+On-nt_r0~G4EzV;EH]~|2+^[zb~~~"
def wild6 : List Nat := eval% b90List "}p)BI6xyUQaj_G~kx;xpvBKDx=aVh~a#s=uTx$;T.*X$~Qud)EAHncrupz.~9U{%_Z(#:-8(.l~%rSjj0OIuUT[pI~$s6/*5>ycFc9M~,y=^#AdO9G.~KN#EwTR9g~-Ps6H?3(~+uKzM[L~4G@Hf~26,"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
