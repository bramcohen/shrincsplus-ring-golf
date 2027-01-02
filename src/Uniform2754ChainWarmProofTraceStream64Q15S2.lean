import Uniform2754ChainWarmProofTraceStream64Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "(.F*mOMW2mqg3ejlf2b*+]Ph}M~]>Y:3ZwB)%>[m;F8/[eQ*cQ=$~$b.Ge7%wMrMc6w4r9BOEs}DPQ~yz0#P5JPN[4AVXT6>10B(Sk~;cSL5Dm.<CvU&Sk3ZBYF7J~')LYHMp6uQ_4>?][(lK08~NE'{,JERlY+[D5*'Cy.~&U,XDeoe)U2.a8T4+v~7S#2#(Nu_H]7fe8%~o@m`&b`o>,8D(]~~~~~~"
private def l2 : List Nat := eval% b90List "&X|`eep:*8A4V1Q~&[>d]S2.oJ;@@Y>~%hm=8,e[9YoaX$;~%<n9Pnvs;h.HB{,~%@w^%P9NLPSnzOS~$Cv3$>k#{|*c_),~whm:cE^S8%]IcS~U0gc_^cIMybFy2~00FrO4C=plAPI|~+WO'.+[Cgt>h3~~~~~~"
private def z3 : List Nat := eval% b90List "sccG[M,7=W2uy}:)$H~@*.psz<zW=VGt+wH[%~%==8v>v96cT@:vHPi^~5<wG]{Wy=l@=tE5<{~%W'fkzN&xg_O}|YTR~B$=f]v5;pKC81qmG~%m_W#4.v83)QSovV~4d1aDK$o.LP*/a8~nTL^<_FPqMRNtu~$])k&zI.=f{E7l~$KVZO3=Fc${h4~)e<g{PK.^_w~:Ir(c9G{Y~Vl<hS1z~k(:%:~PJ["
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
