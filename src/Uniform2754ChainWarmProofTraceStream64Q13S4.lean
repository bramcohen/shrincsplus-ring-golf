import Uniform2754ChainWarmProofTraceStream64Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$ot4q/3b#'KN$*a=vty:&=4~8eM2rp}v7K>D+yF0n4IDH|~[,6^rQX;Xru:p@R]FEjoO~?uu|PkOkm;]@k_Jc4H?P~)i,T(QZQ0OJNm;a>af|~|bJprWq5Kll_Lm#Qk~+M%Edn@Af1#s)0B2~Qzo?I@GE:+ewd/~~~~~~"
private def l4 : List Nat := eval% b90List "$l={(c@CwL.';]q~%4$O{*j=U]5[Lp'~$Kf22L;;Y)1M<6&~s,pm,X^.*'^lbG~[c>ep9]F<J2peB~<WV0HMufndeERo~*Ck7N1x{|sPz{d~'2%mqg9[}GQ4R~5c#e`XR]0w1~X2mOdbKq%~~~~"
private def z5 : List Nat := eval% b90List "VU/C%C|oTH4K.R1~0<Lry,.(;,Nxp)T~$x0pW)p&,5BM$K{~tY6;k8vYr47omD~[pI_m&?T`rnqi]~<Y3E'U{Afvuq$q~*CxLc@|)Hn62hm~'2snf2mj_KuNr~8x<OXJn6C|B~*hA7a/[+AF~)`aTL&8eR~6y.f'.v~D,XX$~<Z6"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
