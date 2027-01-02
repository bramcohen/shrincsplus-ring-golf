import Uniform2754ChainWarmProofTraceStream64Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "Cvo<O}v,{pmVgA'X(K{DU~'D[NIQG0)4,kOF/<OT&0E~0@P3*/:OoFc@I([@T?42~*a`,lB:8$^,sLKY4L<2~%Ei[}lfgu9O10dHQY+~L^gO%suQc4wr>JM}~'wXe]p<0_QRW'V:~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "&T_dY2:A}Qq@dI=~'pd%{?,KsEho=Ht~&joE.Go_'WrWp0G~%9)/e.n.2O2+:uO~$/jB%1Nn?lUbZBH~C9vW'BXGIWGT,c~O&zN/?oXrN9aG~',,&J]Z4t1Z&~=xP++:Sru2~$B/8e4'?f~~~~~~~"
def wild6 : List Nat := eval% b90List "+%>o[kbYB%2;{%K~)1aA&yb0[1(MNWg~&tHJYHwphS&w8nL~%9U^8<>>5@6Ob}r~$/l6G7wFA&v=o1w~C:#n,d0`p7l[40~O'QI$/I]>G7]_~'0*g#}ICNfuL~I77P/#j#I8~>J^vo}1(I~;jnx/%:<~$O6s5=1~)3'2$~6V+~L~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
