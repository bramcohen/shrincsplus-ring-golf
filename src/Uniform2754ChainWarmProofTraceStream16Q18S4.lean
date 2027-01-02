import Uniform2754ChainWarmProofTraceStream16Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$?%T|++(8jiQneXyvFmQdb|U~4bVN_Wh<C1Bo/)VAj5k1%RJ~Tu>`fs^=v0Dy.&2/d,D>ku~F0lNbkz82kR/Wl4AY'Qb.~0).Q{UP}K'5$XQqnOa+E~%ajU2'`SiEPSC55*7ks~HwX}Sh<dYMpX)k$;B~'5qUY.)2yOvhy9`g~A[aq%wGVLeWVa.~~~~~~~~~~"
def low4 : List Nat := eval% b90List "D'JHRm]c4F,W?V~EZ^s}v`Dyh^jXH~Ct?sja8mI2h)nW~;UUWv[d)BpK&je~8's<.UZ[0nD4;6~.=/EB&%)S%w*F<~+/>{O3QE;Yye{3~%CJ8={1'J@X:Wh~&.e6;brdcr3><~5[zyki3Ms7h~~~~~~~~~"
def wild5 : List Nat := eval% b90List "8,.Juwby8(7|9U}Uo~'^*F+&[DuvOy):Xb0~9H%(9GQ57O|g?O[3~l+5,(wc0U6_puUK~*qrYkoB{K#;:RUo~$+:'Cf:&I?z<Y%r~4:veTp?_rS5%p4~%s>jV+LpYyXGVL~(/:wAP^*<y$9]~'a]n1Gn?^6_w~'>i]wnb/#go~CR%p#NaI@~%&@57YYD~,,C>iI~B}Uu~re~&~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
