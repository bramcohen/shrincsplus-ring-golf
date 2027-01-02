import Uniform2754ChainWarmProofTraceStream32Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "okS.{Z=D>1m^G8GQz7P1x~-.Jq=2,q7@=|Z-D5Y)8X]~?Dj{6-6VlPbjV.y}+RC6~3n<?ZQw&f8MKmVBH{Px~'u5ztJ#<KR02zCny|z~r|7qE$QgTg|,bfWh~,W]6OK|)y[V}k&{~eM=Im(D0ydx#q~~~~~~~~"
def low5 : List Nat := eval% b90List "+>e4['YVqJQ9L5~,1b3-wIS,Kw&@3~)fv<BAcM5$xIRS~'+`8mC`T@.b`$K~&%4lxbK`JQ(R`(~$b<.eP(XOa?9P#~/3b1t?8hh@){E~)ZZ&}lVS(Q:|~I2n:eKMkJ1~$hA/]w`I=~~~~~~"
def wild6 : List Nat := eval% b90List "&YV4C1};1ecUS*3~m0]mG%n3'9`on;~,c(GU:P$&/H;c[~'3&UAmV|*N&`Cg~&%k/,aJIyG`oOt~$bBL;`PD>)`fFg~/4;ZnKL_tB?*N~)^}f8i*R0e(h~V3=RjMxTA5~A|l8#jpB_~>oj`Jm33~$Mh,l^T~(&j?@~.c7~5~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
