import Uniform2754ChainWarmProofTraceStream32Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "k9e,#p+9K4?y%sE'VqR@c~,1R3pEi}]P;Y*Q`kqvCP`~<s#7D86v}fzLwi1Ba,la~1]_`Yj)#2AO_$QT2.su~&[v{]nt+6pe<=sjgjZ~X9}sXb@Gsai8?lZ8~(`C1Mr|SQxQdd6u~;:HZTE)2Dpr#g~~~~~~~"
private def l5 : List Nat := eval% b90List ")b$L{mo6@IIFf^~)'Jyz76oYzk(>q~'/`:(FMV0A@g%{~&g]KhMVhVvqSk'~%H)MKWMO]&Yh<{~$*Xu)i*k*T:Mc0~7O?pSl}DL(GSJ~&:5qc}4x$4D/~4+KU49MU2+~]M5A=%.d~~~~~"
def wild6 : List Nat := eval% b90List "$?b)9?24bVs&)<C~@5&:+eHrP4aF;Y~(4j(J}`*Wn'L0$~&jP@k?QfH0##L]~%H=U9M(PG|@;8A~$*[#J>adiO3QA0~7OPk(_:Y}(WPi~&;=jS@M}cK@o~88.&F`>wZ/~,kwV^u>:y~+WHNV)Q6~D8HAbP~vBLd~$Fr~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
