import Uniform2754ChainWarmProofTraceStream16Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$?,:0Sm/b`*i*(soD5Ej4u~1x69d6(S1@s@Jp_s8h'ZW~GYVr/Enzd*^C/t4dccqY~3>0J@8=H$j}pdbHLA|b~&&D^{j%@n0vo*1PYG:~C8#dcOEOLr*i3|w@~%>HZL2E%Zvdp5T&~*@b%}G0b+I>]q~~~~"
private def l5 : List Nat := eval% b90List "$&UKjcWG?H?G+7~|AR4Ia^&o8Cb]~$*_v$HxXY`FYlW~YeXc9sU$RvW&*~Jfepj6r(>GuRV~4[,913nL2hvMJ~%oP#VH2L6VwX8~fAV'pU=+([h~%,0|KIg%#1~&l%=098{~~"
def wild6 : List Nat := eval% b90List "(7/SAp4'n1@;ON~$ps_cD:v>yt[uH~$02St57DvTWR`R~Yv>bcD6p=BS&A~JgcHvpr'S_}]X~4[42OyosV}NTB~%oPVyh@rfsW0E~fDfYA.b?hqy~%9/4fD]('B~B5DRjlh;~<8o8HYP~;Gu(+"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
