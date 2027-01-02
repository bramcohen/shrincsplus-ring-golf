import Uniform2754ChainWarmProofTraceStream32Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%#Y'kGcMDiKHn6s$|f)3YhO3:SD#~>2/J)PoPWHJ:mM.KJpD'IYjz.nG~`in0:LFE''mrD(QF*xT}h=1/+%~@Z#}2E>O:j.Et3En6'6a#B$x6~)chu*E@w6tBYfXdb;LJai?s6~zMar8NG{(6$|dKHsYo,MA1~+:+VvRCc*hp|;a]n'+D>L~V51lM}>zuTDH*b{ik>*~%OkN*0PFXruC6?Z@mX~*q^)JI/sXMnf<RX[~~~~~"
def low1 : List Nat := eval% b90List "9xaJYtr51j/2=~IEFT0l6i.oJ)1~H[)vGH$6gf=>b~RrD}:u5qUt/[S~Xu{Yt[:iUQ[7]~]8x>:.%lBV;)<~$2jIvrTA4>p5bY~r}+[75{n+7X'#~UabYC*Ab=kM84~)ZJFN|I>F#805~~~~~"
def wild2 : List Nat := eval% b90List "Ba16O#U^J?rN],>;/dl~:MI5FXT}/Wi>QaBhJO|~*OlEk5T%@@|B(A^jum8~%(.`6e#16a%W:bAVp&2~GeYz61vGr8YK_ga^}v~'mZ?<p;My?g^_*Gw8P~L76O{O2g?'OX4'3a@~%YhF2kgOfi%.&M*q}~,u6zI{6<#ZW3M|D$~:#BLyO(DuW<7+%q~8ZB8&yP6fz]W$G~ql{lJvAJLRAa~%2@cVqxoi|2~&;XRh/%xu~%:Ih)]$"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
