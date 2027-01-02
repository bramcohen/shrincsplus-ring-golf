import Uniform2754ChainWarmProofTraceStream32Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "&,P[XgdF,A@xd53W.(G67v~LL*q6@*9;#9T0WjM.*gUB~$C7zp+u|G3`b^Tc1O2@J6~}+^|(.}*V3&gseM9X&>~DzeH,%@gomZ5@P>8Hp~*l`b<z_}|5tF:&`9N~$=ztym=fKTKmDz,C~0&m`JFZ]jlQXWM~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "k+z:[>?BFF|'m/~^r2YaSx:b#m%j6~NEgFl|?|D(MugF~Tz8_[/kKs6rBT1~@}h'uw[WOX)Uqi~2Km0OSr&^vscq.~$z^.*lXjI9fdwx~$I)D||LJ;Fmyi~/o4WZRBkVZg~mr3Div3V8~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "%<J$z2U.cU6XcZR8~PL|eW[LpLrnH73q~%Wq/cIS`LL<Y]FY~Z*.$t4mp>6W&oL~AGk5]2(].eEtmR~2P8so<eF0&?sVI~${'jqN[`tq@#g0~$KKfwvFrM`U9/~8spj2Vr`X$F~9*`RsjOnu;~7U]l|F&E6~$lHEWd*5~/kX1eO~b7%t~%l$~.~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
