import Uniform2754ChainWarmProofTraceStream16Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$[Ju?*x2)+.1P46[SYJx@BMT~98Bcdcs?fV:?$^',#DHWYai~d9Syp?]Vg=6(d{(M&]j6;`~RIIcr3@7#*mhU(]]D.&Uh~5G+`N9mg`+di9<t$a969~'/)y0^x[Hnr^1h[iVGF~avO(;TUON$naPy/*:~*O$%'Bx3B)6kVb;e~_2yCv4bqIX;(Gd~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "c*<DzJA)v}GI.q~ePFAm1jkJ9;,]{~`nL@dsUA`D<lD4~Xm{K2Y#BY3t^8B~ELL:(<`(f)aG$M~9nQb}e?B?9<sXJ~2V1CZ%A`Z{zOVC~'6^RcaK7i/60kU~):ZDACXVIsYE2~JT02]zIAO6;~~~~~~~~~~"
def wild5 : List Nat := eval% b90List "R(CzLi[artp>2VqLs~.mvcKDI<mf=qetRHM~Vecep@{mL|=1&j0R~$vc<To.r:ri'nf;K~6RVQ{Yyl+(Gz04>~%U{jVsxg1Zs|_$+~EoZ9Ts}u<wlMo*~(Llq#54>X=+}tl~/$CW@y@.]pBol~/+<H_Zx6R9xo~.=SGS8XN^U'~yElG,0b=*~)63&qNOz~D6F}#D~$N$^w~'X|~0~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
