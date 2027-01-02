import Uniform2754ChainWarmProofTraceStream32Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "3ebLb,|MOfoDGJWR5bDuxVy~%1QR6$>Ds{WWU2$a,?2AdF[~))<G)0+kx?EQ>4u.KVeYBy~&j)UyTUxbL0:kB?NC=Z.I~$2n|.|vtXbIQW3JKTdc6~7s_:_s%eI`0O$t)3Y|~%Z?x7O:{+`^F+rNm8~:&|vGb}UYLl.THY~$EK0k>/ptl[Z^]~~~~~~~~"
private def l4 : List Nat := eval% b90List "2f/}*bqwFM(kU%~1hH<e}pw*EdoPD~.V,ORHNvU:pSCH~0Q{&qLx=^OPxoO~)CV&8m8qreFw{l~'|B6ea:UK8,dV>~%:H]xn,QZ#fy2`~>k)ED:1IuaWn^~0jHo^c`$t]l0~_c4&u^Y}'V~~~~~~~"
private def z5 : List Nat := eval% b90List "d7h0jB2<p|+SY3`Y~1{/%>Z.fo;TKD(ND~bkT46lLEL#c_ql)~%@=wfL$7[0?DzOb~?M@#R3t8b$Hv_z~*bS,hf'ls*7)];~%Pz$AJFuYKR@4Q~@9wX[{:A;0]hv~6A=2l>EJ_3x{~1$JCPIC^)S*~/dDP|W@)DF~f+`qi9`f~&&?Nsmc~,0<i_~6oE~=~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$I)Pf9S&+uco,4vL@^3WOz~5:j0.I,i+w:{.#SDGC8PQ~TcVVy{}wj{^w>k1wMnwz~BF8{9YRWWkfnI5pE?M'~,I4P1V9%4znJ489}Ty~$m&*aZS67_.u_W0y>~947cTDz4.KCFn/]~$e+QDV1Nz$)Hj%~~~~~~~~~"
private def l5 : List Nat := eval% b90List "0B^1FAC5a&}_E$~3Ek'q&qP0nyI.:~1)OBoJc^&9LAmX~*A(Muyt|#o%$Dq~(DebFa41,'[Tbo~%E#KA)A9qBrGA=~Bn651S55kmiJt~49SrV>]%$euC~$1e|X#%vSr7~(>{Y)X:H)~~~~~~~"
def wild6 : List Nat := eval% b90List "0FXXlCR55S{euH6~%b<:L9jlU1kS&hs~;GNOU/XIU`p8(e~*YcW?j0+v[o9Bt~(Fg^=mO/R(ckk0~%E:H&Fz%tn'd)G~Bp9Nk9`?e?_PG~4E:jTTa]sGsi~$_=Py5Az,K/~$3QdULS}s4~$(%v&SYF`~(rdnyO|~<Fk1A~nG+~$e~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q16
