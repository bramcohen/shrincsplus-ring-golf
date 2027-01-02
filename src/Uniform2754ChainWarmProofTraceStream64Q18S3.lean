import Uniform2754ChainWarmProofTraceStream64Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "fiLQo<sT(R_r7sGy1Qbrxxr7~,CHrqDQ+8kEYcwQ{No]J4Le4~?:}9+(Ha*li%nUy)LT|K(0D~7&rlJ]B|@DEPCsXT0$BGoZ~)g>*>er)a@]R0169/y9%Y~$Pm#PD'IH6mU3PJ#v^O9~8hN)yHk3a[nXH}ix#M~%DrRWAbhJ`VMp0nB{~5?^J%TmCeCE7/2m~~~~~~~~~~"
def low3 : List Nat := eval% b90List "1`bQP|ap2IA7c>m~2E52Qud10qVI@OZ~1gd](plw$wh&5;W~,sMZ>J%E^Q]9e$`~+PCa%{w+'i;.7)I~'t?D(q,>e:6)B*A~&9>co$({AO^'hqG~uQ`KZ`[3)j+@fi~$aIDyD^bl1Ra?k~,J{Jic45c'z=~~~~~~~~~"
def wild4 : List Nat := eval% b90List "(BQXZX,sclN>9A+MAe~$FqyurU,ueF=bZJXSS~*@EMHRk/]|{_6+@ff~EJrmT:QA'nM#rjXV~'?FOZ%^A*qpES]QB~YIJ&j1x1f,U[$>W~*j?<dyf%%|2eC7j~$5a_]Qj+XaVv)5V~%l+,D$@;2zWL6e~%Z3oZ+ZVHRK`[~%G_P=l$:iQBP~5X[w9l1[1@~$05R1V5]z~(*:tGSp~5>Q57~ODF~r~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
