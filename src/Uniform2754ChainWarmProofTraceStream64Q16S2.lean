import Uniform2754ChainWarmProofTraceStream64Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "'U@bzS43]4Ox^Oej_29'^B3GQ^~W68OG-4_D'Qfx;$az8F%`H_K-~$Xj{@Szl8zo,*{k^g4%,[t'aq~{c+6ES68&&TiR']a626^dh<~=^sm*lRLgyA[Cj0E@A4=EE~(%vd6P5Aqr}tC-Z>e=6;6~^dWq6M?C#rg^$|Cg3g}~(QO-_#7`'A-:9J>/qD~Em0vwikPAgMGxw`+~$ac0/0YUaV)/x;M~~~~~~~"
def low2 : List Nat := eval% b90List "'Z00ET?{8r56OSx~(=,b@LqGq2#^-0X~':ArR'o#zIds}Ve~&11x$wF<;>'8;qO~&$:Q?6W{eYfa5oq~%0.Vrmt2'I0*Iee~$M5eQPqeF'C'aCg~m^vD/LPS9RPs[`~5injN:_|@u:<DB~5MhjC&n]8BrSg~~~~~~~"
def wild3 : List Nat := eval% b90List "$x/x}YNjb-5ix2M]mI4~bbOJr#v6hPiAB85Cz.~(1z<bJbAp,Z_&_?-HA~Jxq8/@F_qP7n7Se;Q~(y,zw5fc:jGCOFb=8~j+I/uK9sZP[|gMOy~)VLs)k,0CHr>|I$?~J#[p|gEv;?q_j;C~$o^z?>A,`4S5q.}~&s9i7W+l50ih,4~&Q}&Du#E/R/}%~6|Oh7s|M1wj~xc[*D?{e)~%t37_xJ=~)*Q`p-~*pf.~'d"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
