import Uniform2754ChainWarmProofTraceStream16Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$#4?BJuHK>_*Q5J}yND9;f3GRwk~/8/<||RP9kOYr{UWxH`{%lEGsk~F9r|x>YIB}%yjxk-q=,d#EznX~;(>|O'[Xk,BNRBX+>J;Eg5yT~+=Zcdj&;iVloBov4?]$vYMM~$kF54A[PAB*DtPWjWJKTH7~;1Cc-bbki0qCt`UN8_{D~%^'3`:.M]mNp%EDBgXj~6^Y,HsstpN5zsQVd`~$3n2d+#'oJ,C0[?R~~~~~~~~"
def low2 : List Nat := eval% b90List "/UkJxj@t?[bmqb~/j'kIE}8;(&;0/~/S6-Q/pyXY{;>S~/|0IMDtMQ{Mb8i~,x3vH7+aa(ih{9~*Or`;l=9/>uWtF~'z3nizHDwpr&]b~'-QAT$uEv7AGNK~$>Se:Y(4#g,%:W~C@'<vFH(^@SC`~~~~~~~~"
def wild3 : List Nat := eval% b90List "SU_z@be<?ree;C'?}'F~8|I%|nmswP5Rju`s+hq~%11#o4]'@PBPSb#YR{g~6awrvGnH}<]qky9T;&~&%jp2:(vEhb?*OP<r+~FjY@R'0h.3TnVyBwY~&B>A/_}*Pm$Qy5{H0~6PB=hs;i7G_.9k4D~o'U;N>8VGzmRN5(~$sU.MGYv1/'9Zzl~$m+IRq$J&1.uUm~.yzMDl#xw|.)~`[ycdx1#U0~%W4;a+>9d~*7#yJHr~0z%{x~3^<~."
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
