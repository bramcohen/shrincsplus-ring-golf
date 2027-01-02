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
def kept1 : List Nat := eval% b90List "$8?ejJn7pUA'90,]ye_0)ICXtK:R~2sk<G=FAYc'|9XOu/iU.AyO6Irl~By7ZYCN<z/{rbj[%i^ImJaeb,5~/Oumnl|Ega(hqqWPx]cRMIHHL~$}WS=Se9IA0Zpi*L2GQ<#9l^~6%/V+;=<UsgPFF2`TlstID~$32ijGH}}zr8ak=',,20p~'O+oL8=HM[@GENp6p1p~/G2}&d3zW/a,^OuLD~6BW;p8zfjJ?(@:J~~"
def low1 : List Nat := eval% b90List "~~~~~~~~+rX>ATao(x_`K~$jeq3r8gKt6Z^~~"
def wild2 : List Nat := eval% b90List "G}?dP*J;Tdb0ag$Sf}~=Fp`]fUVPu;'vf4m/|~+#^H1<S4nO>UM^HC'0~%2^CX]CW2]+6=Yd%wt~IM*<35z<Q0_cz=d*E~(&bp#MZ)p/80[2o?R~N'%YD(tM#@w4W9du~%dy'0VMPo$}VX?UC~.?_a<`@ORB,C'Nd~:kj$ANFw@x98UO~8wr=QMi2>e;Ms~8$zIG^jkkv7"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
