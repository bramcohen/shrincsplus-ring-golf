import Uniform2754ChainWarmProofTraceStream32Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "3ebLb,|MOfoDGJWR5bDuxVy~%1QR6$>Ds{WWU2$a,?2AdF[~))<G)0+kx?EQ>4u.KVeYBy~&j)UyTUxbL0:kB?NC=Z.I~$2n|.|vtXbIQW3JKTdc6~7s_:_s%eI`0O$t)3Y|~%Z?x7O:{+`^F+rNm8~:&|vGb}UYLl.THY~$EK0k>/ptl[Z^]~~~~~~~~"
def low4 : List Nat := eval% b90List "2f/}*bqwFM(kU%~1hH<e}pw*EdoPD~.V,ORHNvU:pSCH~0Q{&qLx=^OPxoO~)CV&8m8qreFw{l~'|B6ea:UK8,dV>~%:H]xn,QZ#fy2`~>k)ED:1IuaWn^~0jHo^c`$t]l0~_c4&u^Y}'V~~~~~~~"
def wild5 : List Nat := eval% b90List "d7h0jB2<p|+SY3`Y~1{/%>Z.fo;TKD(ND~bkT46lLEL#c_ql)~%@=wfL$7[0?DzOb~?M@#R3t8b$Hv_z~*bS,hf'ls*7)];~%Pz$AJFuYKR@4Q~@9wX[{:A;0]hv~6A=2l>EJ_3x{~1$JCPIC^)S*~/dDP|W@)DF~f+`qi9`f~&&?Nsmc~,0<i_~6oE~=~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
