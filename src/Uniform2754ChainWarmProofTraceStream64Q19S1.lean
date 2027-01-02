import Uniform2754ChainWarmProofTraceStream64Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$&nSyzpIpE,FrB#I]h<9cVD?'133~267B6#q%3]?Rqz*YY,2*KcZr27W~GUVy'juGVn$Rao&fJ`1#L(z$Mj~;1AvL*D}^WA_O{AL(@PI/8`OT~*ltOMO9YW0[U;V=8(<,YOmx2~$aL2[>6CI<%&mM3L97A4;o^~:YyDvGodE>h041;d(hE,u~%T/s*N:PX70nE&O[uD.#~7PeZh@,Z%;%1:gi7hS~$:b<Ow/]'#]a)W{4)~~~~~~~~~~"
def low1 : List Nat := eval% b90List "3fy`1k=>k==PHh7~5OItdYsM0'210c<~2<z4sP96sm#2dB+~/{|S^6D%gA}m*tN~0NgfpM2V#c*xCh8~*E)&U098;R${,Ox~'k$wR^Mq#h=<?Jp~&M)&qW,?a9/akuM~$X=On)eN{QTb(5p~IqPY?|T*;ebR/f~~~~~~~~~~"
def wild2 : List Nat := eval% b90List "?I.74DoCP3w$2CJt/Odx~3'VK^%vOmS4A0l>@N2QV~%jbk(t3q9fI=@o^6Ea_C~X6jYaO,vde8uaqrM'&*~,j$q$o>>Hl,wm3Pd]@4~$?uqA>qZq36A(hoIU3Q~.|3@iU|<,'0H1.]&CK~dEE%H?o>Dnuu/FZ^N~%djV7Yv?uBp$^ym%8~)+;i5,i5z%zm7kD5~(r`z+??+V]QfpEH~SmbiZR*:U(7.=~&OawDe0KN_0+~5}gjmbS@Al~mee+&zDK~%STjXB%~(nN,s~,CS~/~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
