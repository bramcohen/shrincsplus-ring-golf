import Uniform2754ChainWarmProofTraceStream32Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$8?ejJn7pUA'90,]ye_0)ICXtK:R~2sk<G=FAYc'|9XOu/iU.AyO6Irl~By7ZYCN<z/{rbj[%i^ImJaeb,5~/Oumnl|Ega(hqqWPx]cRMIHHL~$}WS=Se9IA0Zpi*L2GQ<#9l^~6%/V+;=<UsgPFF2`TlstID~$32ijGH}}zr8ak=',,20p~'O+oL8=HM[@GENp6p1p~/G2}&d3zW/a,^OuLD~6BW;p8zfjJ?(@:J~~"
private def l1 : List Nat := eval% b90List "~~~~~~~~+rX>ATao(x_`K~$jeq3r8gKt6Z^~~"
private def z2 : List Nat := eval% b90List "G}?dP*J;Tdb0ag$Sf}~=Fp`]fUVPu;'vf4m/|~+#^H1<S4nO>UM^HC'0~%2^CX]CW2]+6=Yd%wt~IM*<35z<Q0_cz=d*E~(&bp#MZ)p/80[2o?R~N'%YD(tM#@w4W9du~%dy'0VMPo$}VX?UC~.?_a<`@ORB,C'Nd~:kj$ANFw@x98UO~8wr=QMi2>e;Ms~8$zIG^jkkv7"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
