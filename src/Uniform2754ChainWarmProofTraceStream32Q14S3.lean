import Uniform2754ChainWarmProofTraceStream32Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "{lt#jxklT+OG9.XoGPqT[LcV~.H-UI&@``Una/mbCh[fn'Q)|~BFMTw'zp[RYyq]R#zh]_?_,~4g5xed3g+5ypWk]VZHULtI~'sJ%Vt?Z5|kY]ImB/}u,N~mX{KyL-`6u7_Lw1^y)g~+<We0?N9jC`l7U>_w9~_@_G##M>[qd;XGKf~&HP&Huufg[A|q;P~,VMhqja_qpo6)~~~~~"
def low3 : List Nat := eval% b90List "(}fhtQ{$y>8VI,~([|Rw+bb7xUa0z~(lTJvjQ0XLkC$T~'/ezv6PF1x_w0T~%}J][*jkXKy$&k~%1_v)o$&nas8o'~$F4p@O`tIGE+$_~at,Dt=[/W@,AY~*S)S*QL%[96}Y~s2*HxL^=kj#~~~~~"
def wild4 : List Nat := eval% b90List ";uAJsIbj$|alGBw>w~)KQ88mVZ7BU}0}o9z~DoZ?Saw9.Tpc<Xes~$lI`:(CCI3*V3iKQ~8[Xl1I]p/O.KkM$~%o.YZ7tW|$CjUB1~<%ayuiQA2dRP$X~%6IYbMD0`j%5Im~0F}#?/1oOAn9z~1%x]61p,7Wwe~/KH;[h(7A.X~RrVjz;1;8~$D_TtjO0~%/dCkZ~$R)'"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
