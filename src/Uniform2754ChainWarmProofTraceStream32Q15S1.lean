import Uniform2754ChainWarmProofTraceStream32Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%?nN.^ZsRF=#+ZK*%>[=2tka[O=i~BltNfB@+.D/{4VlzIn>M]|Mxpgh~mCXqch.o?|4Qpfz*%)W*([Y^G/~I/SiJ*U]qB.O`WP^Bj*x.5gW?~,K>7}UguG};wud]l+36Wis4{~$Ns_FOo:T|`'R8f|;QI7I]j~2,(:x&k@XHkl1dH&v6ef(~$*@VL>pC)&HCsbNxT=Tv~(LKn[_]m.FE*fa@5:C~7xpM@&57cZ$5g)bC~~~~~~"
private def l1 : List Nat := eval% b90List "$5:Rh=*w|UuYlp~]5dk]la`M={wm~}KW8FCa9*C;X,~$d@v#*v*|yffs{~$bA`xR;lGW>H*+~$h;S{d&{75#`}5~%:@,ms7G6vBPGx~$2Qjnsay?qhAY2~o3j26XI%BF9$c~7$w_;rJO#@<#D~~~~~~"
private def z2 : List Nat := eval% b90List "$#/7OH}Wuc7[y}`BKaF&~ftY62F9*gu+4tfP]9E9~:<RXXb5P9}$0%kQn<,m~)0JVP1:r&932269?J`n~$5bSuE:?46s/|qGm^T_~2FUdrYcjw26X9#6/gn~$C5O@FZn4bi'I|_XI9~*jzuB],XNCiw6^ak'~A[uL,OVl4],B.O&C~fzrx%Kg`bP/`yIV~c2t<IH/>A@pJ_/~&8Y4hQ71U&.</~.e#q'|@qp2s~<1=U'H2.l~E/8o}pN~8u/1&"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
