import Uniform2754ChainWarmProofTraceStream32Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "C%W+?EByS{Qesi8+)c6.rnZ~'T&')@t'm5ZVgXSpt>dT%wD~1ONE>B@`O#`'kc/ptdDNLa~,qHc+Ll=rGYr$]*nt'q|w~&aCIZ)2[<w?}VJC08oXv~r=Ppp%DA|f7(BqVC66~0iY><fck?SZ#YLxhR~$Uwz8B@:]kONpX[I~.gTLR)uPEJr@yd~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "k%}p(dEQhXcyA_~y>Nz0=o5}SL,i(~p57yroF}B0+TES~PgJa6m1Bk2p{u&~Pb)3IYW+;w}+)/~Bf[p<mM+]kfl'S~1owuJf&]U>Bm1D~%*D1MU_;bSe^Zq~$@{i(/LH{J]ct~+2>)CwP|yDG~~~~~~~~~~"
def wild5 : List Nat := eval% b90List ".F_EJOjDE`}TJEbby~%I^e0?w5Q4X^W4')Z~/;os[gSOQRhpGkkS~IB=PFsU;?u,vf5U~'E@k++MRpKZ7x=V~oaW{H@CK_'ZvM8~5yYLwIv*;d^h}S~%C((SP36n|8jdi~%B?+JQZYjFAq4~%DHD?VEIwdH}~%53/(Ps#MNf~5|WswxA,6~$@_pXFwE~)qa#si~?uhn~|.~'~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
