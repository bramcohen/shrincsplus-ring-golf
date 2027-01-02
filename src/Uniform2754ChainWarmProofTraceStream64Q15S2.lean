import Uniform2754ChainWarmProofTraceStream64Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "(.F*mOMW2mqg3ejlf2b*+]Ph}M~]>Y:3ZwB)%>[m;F8/[eQ*cQ=$~$b.Ge7%wMrMc6w4r9BOEs}DPQ~yz0#P5JPN[4AVXT6>10B(Sk~;cSL5Dm.<CvU&Sk3ZBYF7J~')LYHMp6uQ_4>?][(lK08~NE'{,JERlY+[D5*'Cy.~&U,XDeoe)U2.a8T4+v~7S#2#(Nu_H]7fe8%~o@m`&b`o>,8D(]~~~~~~"
def low2 : List Nat := eval% b90List "&X|`eep:*8A4V1Q~&[>d]S2.oJ;@@Y>~%hm=8,e[9YoaX$;~%<n9Pnvs;h.HB{,~%@w^%P9NLPSnzOS~$Cv3$>k#{|*c_),~whm:cE^S8%]IcS~U0gc_^cIMybFy2~00FrO4C=plAPI|~+WO'.+[Cgt>h3~~~~~~"
def wild3 : List Nat := eval% b90List "sccG[M,7=W2uy}:)$H~@*.psz<zW=VGt+wH[%~%==8v>v96cT@:vHPi^~5<wG]{Wy=l@=tE5<{~%W'fkzN&xg_O}|YTR~B$=f]v5;pKC81qmG~%m_W#4.v83)QSovV~4d1aDK$o.LP*/a8~nTL^<_FPqMRNtu~$])k&zI.=f{E7l~$KVZO3=Fc${h4~)e<g{PK.^_w~:Ir(c9G{Y~Vl<hS1z~k(:%:~PJ["
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
