import Uniform2754ChainWarmProofTraceStream64Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "jU}1c&iY0ogmWkFnG,lSR~.3;Zw].fUVL7nkNjH`&}S~B7jNZYyitgJZ>Z_(Z^Sk~:/yWMBzjr3Lm7/7w#8=~+<av+3@ObI@v.09Vpu~$z<^)z|f1Qh[2*+Ak~?%5`ppZ,{o|3dI/~~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "6EQ&J6K{0Y#J(DR~38J[8.8fL`xoYec~50o5g;1bo+ap,rR~,?IOIP'|I<fgl%+~)kW@w;trx^(;<g,~${B>ISOz1RS5gbD~%twbF`LJ+n,0wS~C^[=;/(v1[o/~%{>i?XC?E*w~6<|f=$.2>~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "v34p(g1viOP:1Za~BclTyzs%h6Q?RQL~6/7.'d4v6g@_[*W~,C#).T9Ce'#R:3V~)khkeW+$eBJo^^4~${CWA]5CmoHDsjN~%u&,z=d(GDrZ1+~D9tz]vrTkjgw~(9sB0`2u(u*~(>cz|nB6.F~'vSTtK{Jb~L@NkyY;~%zmU;U~3FB.~cY~'~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
