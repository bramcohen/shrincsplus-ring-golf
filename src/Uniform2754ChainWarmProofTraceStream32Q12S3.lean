import Uniform2754ChainWarmProofTraceStream32Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "k%g1Tst1p,At@L8lZ0$S%pan~+XxleVO(G[%}DI0'_oQR.m2<~:GwoX$tj'X%D<b_S'WDREhz~.eo^Ug]kQxR'18,,Rsv`Ia~%I}q@X;i}@<`q/WWc:m03~@zJh7kl[z#TXT%86.xp~%S<*0<wMXW]Mv#weDZ~1Goek`7zQ#.rfAF6~The3{1Za;$srtp~~~~"
def low3 : List Nat := eval% b90List "&+%^fbMr;LakhL~&.K2obU+K$6B^=~%uH.w+aMf,J)Sl~&5zGr`aIT,v,?B~$s4kz]WU$UB`'p~$bB,)jw*NP`Y4w~{?pJ6E6n%WeDx~?2/Y@S$|vubFC~&65^V[8d8{(]j~*Z>KXjL_n0`~~~"
def wild4 : List Nat := eval% b90List "$teUd`/&I6M6;o9S|~N?5|SN8N+9M*AOpo~%F7*Kq<V8Kw$Owrg~/$2z=%?OD8FwW/H~$OnqEUD&uDHztg;~6gzO2AvB:&:&+a~%V.lZb%=8h<<c>~H@3.C=`vU]LTi~&XtFfcPBn@&JP~y7jQTu{s.g[~kk4+?6El@b~$RHj_AH&=~$>q+C_("
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
