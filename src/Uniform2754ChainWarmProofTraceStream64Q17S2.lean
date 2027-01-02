import Uniform2754ChainWarmProofTraceStream64Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "*''I>o2^iDO@1Ig:;[$2QR_fD>~w#=)]Q2`j:cQeYaoV}}4R9IdE~%Up[u4S$oNFndbpS{8f';WD6%~$]j9uQ:uPltvf9duUxBfCm<L~RwU5ew)qfmyp8*YZ}O+55T~,LY&30z$rgB8wGJ6&rDw3~$@D.=Z>?PUq@o$xR)K5,~/zuXW)*%*DcxT;dw@o~vq0[}/zwHTWNOL@<~'LY[4l=o2drjo&3~~~~~~~~"
private def l2 : List Nat := eval% b90List "+HV*5{.?$?#KM5m~+_nd_<]#>lr&`Zl~+'+<b3q_{f{><0V~)i;RBz>kd8|<kC&~'MG+}zS0v^ti{#/~&d`)'%SUyLCtP8,~%q&.F7ARiB,ZM,B~$6g+BELNy9Yx8?P~W}d`{#I$a@x2.r~T=YFvpF{S>T.m~~~~~~~~"
private def z3 : List Nat := eval% b90List "(kxke.EvRzpFyc{w7Lz~%,C'DCV:|&DTN4S+&Ns~3]EjmVG;M[<04Aa89(~$CeU4z.p8*mHIb0(a|~5zA4nC,V87urI^Tj3~%C<x4Th4U9XIgqoEX~7ZP#H41Y6u(7w8}I~$='X'{lePEk@O3/s~(HQ$@)NQ3sWM3hB~/?U&.u3ylBiU}A~.;Y1|kl.Yu[bh~g(4nq@[^xaP~&`lZn_Sim+~1djR/$v|~ILa1,k~kYfb~w3~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
