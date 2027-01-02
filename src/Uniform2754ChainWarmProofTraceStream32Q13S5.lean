import Uniform2754ChainWarmProofTraceStream32Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "K{j&sTqq7kIqh*U6U3wE5~(4yC$L':/[*?ae/$V#@O'~1#n@=z2E&i.2E45K[i58~*6<L9`x[=4Bj2alQ>/4~$j'X2r1o|T42MeL|P9~:c1)PaL]&>oA%%Y4~%?kG}g_'|J@Ow-i~,0{2G{i]Muq|V~~~~~~"
def low5 : List Nat := eval% b90List "&QV$Z_y}CWOb60~%y%GZ(NPQYym?{~%Jl%$hhZJf?bJh~%1WXr0|x'#2C$t~$4cBmOoP,EaTJe~SUGnZ:')fz,d2~*3-:UOVY4F`n.~$1XYZZC.ndpF~((fb8HT+`@~2<1e4rH%~~~~"
def wild6 : List Nat := eval% b90List "?QF):3}0Pcj7[o~+*T.FCa'3*k9wl~%cz+VF?w?B0sn3~%2Jh}@f,/dgD_e~$4hDeVjZ?v,`Uu~SUt'wStD)J<i|~*31%_a,c[`>HP~$1o;_jxjcL93~(|f8cfEXSM~%8&r&o<Me~$xg:M@@Y~(]^`A:~,j%X~*a"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
