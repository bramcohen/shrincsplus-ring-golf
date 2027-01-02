import Uniform2754ChainWarmProofTraceStream64Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$ot4q/3b#'KN$*a=vty:&=4~8eM2rp}v7K>D+yF0n4IDH|~[,6^rQX;Xru:p@R]FEjoO~?uu|PkOkm;]@k_Jc4H?P~)i,T(QZQ0OJNm;a>af|~|bJprWq5Kll_Lm#Qk~+M%Edn@Af1#s)0B2~Qzo?I@GE:+ewd/~~~~~~"
def low4 : List Nat := eval% b90List "$l={(c@CwL.';]q~%4$O{*j=U]5[Lp'~$Kf22L;;Y)1M<6&~s,pm,X^.*'^lbG~[c>ep9]F<J2peB~<WV0HMufndeERo~*Ck7N1x{|sPz{d~'2%mqg9[}GQ4R~5c#e`XR]0w1~X2mOdbKq%~~~~"
def wild5 : List Nat := eval% b90List "VU/C%C|oTH4K.R1~0<Lry,.(;,Nxp)T~$x0pW)p&,5BM$K{~tY6;k8vYr47omD~[pI_m&?T`rnqi]~<Y3E'U{Afvuq$q~*CxLc@|)Hn62hm~'2snf2mj_KuNr~8x<OXJn6C|B~*hA7a/[+AF~)`aTL&8eR~6y.f'.v~D,XX$~<Z6"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
