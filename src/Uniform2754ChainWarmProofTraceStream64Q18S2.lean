import Uniform2754ChainWarmProofTraceStream64Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ")3JSm,4v;)9lq:*u.uW(.9&pyv~nad[SC#-aY->90kw[1hSl;oM#~%DwDX<G)a&EoC5mJFCGgvr7sr~$[6e(k[rsRSUt}X&R&G62RJ5~UermstU1xC0WCRPMzQH4P2~.+@/m2ecWEBxqxC^A0d>i~$b*aJR2ctBv')@1}Ug/[~4(uAk}R7{O3L%+_XGC~$L%JmHrF8P+[W0pk&~+*97ac;rhyoEmR|~~~~~~~~~"
def low2 : List Nat := eval% b90List ".7.YV65f(`QzY7_~-jHn{lN3i&sc[Yg~.'ibE]XT%8)L{D}~..v6OBTYY*&P'<w~(pS..iTeci'GzTx~)G$sO&vEma>{adk~&)}][HaLs4}8x=w~%BwCtL2</oJaM7_~o97b<1&;PzY2>e~$#b{vV8BKwE&Do~~~~~~~~~"
def wild3 : List Nat := eval% b90List "-ly#q>k%$xq9ynXA^*M~&z56Jtr7+=udo+,*[5D~A+$XJ`^+)S)&pmWsP^~%]49R<gN&`Gz`{aoYD~F:47RkHY/Wjk5X2#i~'ZB>3Ssm_pK4Z'nHb~Iu?Q.[;ln^r[fC,m~%SziOEIa|#Tkfi9|~-S/ey.Oi2xK}q4&~9wXnw,djY>RIQw~8:J4bY9ftzJz]~$i&6/sfI$ev'~-D{$ThqKRo~RB5de8&S~$nSyEhp~'a/?G~+?f~.~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
