import Uniform2754ChainWarmProofTraceStream64Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "*.MN-BiER<iC7E8tXqRq_Ltbbm~|:?(xkr}2ZfP&XO@k)KeM5AZm~%qQ^}@2;%$-zaDW7MK%bR^65t~%(<e<dR(G?AlN.hs&JnZKbzQ~h7DFnRc'=u@>G|vdrgf)R5~2wL$uAk<ZFG#dZrb6Yqgu~%YS7f9Ws|`ZaZr;S*1Z.~?K6vOhOl}5I8$JVq5/~%]fTA[}.V(cR`xUB7~2yED@J^00Nab&.V~~~~~~~~~~"
def low2 : List Nat := eval% b90List "7xssY7v{%d0UntF~8,?hKb$ELM)oF<R~4KCJ2':>%MQbafY~4iTKm5<Hk+E8Lm?~/)9v3h:.?8tP$}T~.;XCdGq_G{C*0>}~(L0;:ro,oE8,yaB~&_j9m`)lwPH3Kf+~$=;Ag.JH>Z<)Dxf~%'k%}k|C4J#[(X~~~~~~~~~~"
def wild3 : List Nat := eval% b90List ":66|i1+=IH2Ih-ZE#5g~+UteAp{fKItH}]]BEO@~etoVpS1BtiR+^+)Xp8~(n/GowBD-j9'doss3#~qp2Ga;V4/']T*Ei9B~-3cYQ.3Tvt4Iz|-U=~yr30l)'@k2]%|poX~(Y-dU#.dM)|YL*^Y~9eJB^c}Zr;H*N<^~UWj5ZZz^JFk6_v~RBGt.c?N@U_`B~'GNpkPdM1c^M~@Ijl.>Y{B%~$e|8oEgEs~*4pW5+#~9xdfp~Y3h~$$~%~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
