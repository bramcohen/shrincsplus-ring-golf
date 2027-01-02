import Uniform2754ChainWarmProofTraceStream64Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "<(mkr>^q|Y#@@x:N}YYDa~&7$;V7;'aQv:*r']^3_7P~+u7_gq^v(Z_rRF_@]:X=~(79$IJbYBS/DF}`+,jM~$P`nM=r'Ip&4*ZcxnP~;]y5]rFTi}7nCkL'~%ZSdy;bChj+BrHO~~~~~~~~~"
private def l5 : List Nat := eval% b90List "%p'xQ9,s',}jT06~&;s]b$z^>|z]B>y~%3Yl9l?tA,@uJf|~$MY'[M%+r$Fc@qG~ndRH7A<9#;>)4+~6Ar|A.fELwJJ)b~:$oXKLT?JV5S)~$tbm^Y*US*E9~.b>DJ|di1r~OAx&H<vU~~~~~~"
def wild6 : List Nat := eval% b90List "'c(n0/I?][23Vs7~&usl2{2RkF`ORUG~%8{0XKZBCE#{j9x~$MsK6M*Z69RqGV9~neO]NG]nUQ,>yr~6Av<::spD}kc(8~:%%'gtKx@P3:T~$u`4t@#?41P.~2B;hpzXHsd~+XxVj7l`c~*]dIW|b(~GZ=t]3~$B%Cc~&&1~)~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
