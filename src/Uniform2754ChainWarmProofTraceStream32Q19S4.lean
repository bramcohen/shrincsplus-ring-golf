import Uniform2754ChainWarmProofTraceStream32Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "C%W+?EByS{Qesi8+)c6.rnZ~'T&')@t'm5ZVgXSpt>dT%wD~1ONE>B@`O#`'kc/ptdDNLa~,qHc+Ll=rGYr$]*nt'q|w~&aCIZ)2[<w?}VJC08oXv~r=Ppp%DA|f7(BqVC66~0iY><fck?SZ#YLxhR~$Uwz8B@:]kONpX[I~.gTLR)uPEJr@yd~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "k%}p(dEQhXcyA_~y>Nz0=o5}SL,i(~p57yroF}B0+TES~PgJa6m1Bk2p{u&~Pb)3IYW+;w}+)/~Bf[p<mM+]kfl'S~1owuJf&]U>Bm1D~%*D1MU_;bSe^Zq~$@{i(/LH{J]ct~+2>)CwP|yDG~~~~~~~~~~"
private def z5 : List Nat := eval% b90List ".F_EJOjDE`}TJEbby~%I^e0?w5Q4X^W4')Z~/;os[gSOQRhpGkkS~IB=PFsU;?u,vf5U~'E@k++MRpKZ7x=V~oaW{H@CK_'ZvM8~5yYLwIv*;d^h}S~%C((SP36n|8jdi~%B?+JQZYjFAq4~%DHD?VEIwdH}~%53/(Ps#MNf~5|WswxA,6~$@_pXFwE~)qa#si~?uhn~|.~'~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
