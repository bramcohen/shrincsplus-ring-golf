import Uniform2754ChainWarmProofTraceStream32Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "uge0HnjPADkxCX=8hWPxSllQ0a5~..w)2&Y7=FG%[Ba<Wk|{LPW?aU#~:GF%SZLDLQA<+tFeh054ZlFhnb~+k+ZH{DZeR@d,J+^Mo+AX|GDj~$Ss,nW7]NILn^4WA{%,{.>uJ~19t-QVH3#/_0>H^`Qf2S,5~x8ifw$^&K@k<h*Uh&Y1b~&`(+BqQxccRqM]<Lq%h~,R`d.O2DpwX_=jawJ~2aq37,&&mtTUDo+~~"
def low1 : List Nat := eval% b90List "~~~~~~~~*h;65^1(8K?@d~$UDG[qL2d`6pc~~"
def wild2 : List Nat := eval% b90List "@hvKJ3?itW<Q4].;Jr~7}u>fU3RMkT{12J,BQ~)Z|EtNw$D-{_T{d5WX~$k,bhw.h*{2a/fD_W=~B@Ybl|z9F@fsn4_xG~'6L5a,6te$W4.y)k8~FU1bBAS{fkMzEU,q~%=upz03S`sXg2V9S~+mXT[e.ui?Xm_]K~6d5PG_[Ac^Td3}~5>HuMwhAq/+_j~4uNBWT`Cr^W"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
