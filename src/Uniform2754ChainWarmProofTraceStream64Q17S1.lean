import Uniform2754ChainWarmProofTraceStream64Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "o/OxqOe}`7[?p^v@%?Qrtr[RsPb~.v73?TqL)'6QJ;@F_I9Y(A{ftFr~=}j,v=;xo34hUXcWs/7J.3.N+b~34G'0b4f85^RF@uh^pL[@xH{}~'R@}RqdA.G1VY)Zqy+c&<fc[~pJZ1Xtv7(%c,Eiy98pCFik~,n<k8pV;gRIsIq2`&CF<V~xK7zr1XGzByALcdhd[+~)$Rf}1}iJoqNm6tIz@~@T_A%3+pf?fczQdf~~~~~~~~"
private def l1 : List Nat := eval% b90List "'`lqvtRhIW:mX]H~'d(zkJMa'9Wwo#p~'B>8I>dY&&g?HT3~&|tQYE)D2$<iDyE~&BRBc2NpBE=jkj3~%T50_ijd7XlO|wn~${%s6[RM;Q>p(%h~$4f#8>H=49dPvy,~Z9+:J{4fLHV[|)~1}S3Qk7f3*gt8g~~~~~~~~"
private def z2 : List Nat := eval% b90List "(v7yKKO5(ppb2DP.H<pn~&7NaR/w;N_pBb3JD4n6$~Wac<}nW^{|[XI2_c;(z~.jP(eEnq'[Xird^_GwX~%$K=SYRsHgmP1A[S|U3~<+r_Q..QBoCwU9U5K=~%;@VF$@8P(ZC}/uLR'~1'5C=t<X']`/O|'Yj~Ud*BTcNZrVOW6qy)~$:2f'GApsJOe6:n=~$4noaBYJSiXPxQQ~*Yx#rVi+qAf4X~IHZi?('6#wP~$U{p}PJPw+~'9N|XtT&~*yp]i%~,6Rb~'|"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
