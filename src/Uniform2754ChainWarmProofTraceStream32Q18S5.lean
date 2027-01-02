import Uniform2754ChainWarmProofTraceStream32Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "%I*UXk&qw6$A+cM7RW>wUJ~BlGlCiTva3wVrC$j=VZm<~$$&+9wBc4m{8]iwoj;SvM~chKG]b^G9Cz'M:*,9P/~:1Ju%C,`.@Ja#%0C4f~'v_m9|iDQ8=[F{c|I~hQ(9a_B?QvL{Y'#~)96:k4v/q_pICW~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "FV94jw6?%cnk5d~B'#ILgf>kVOyK5~@rO;hkDK6Tq35i~;Q`^KfM=8)z=RS~4(#w_YeK*>2n|J~*<P*58IR3OKm|7~$L9X/&|riKr?zh~g:/HT/hwfD&i~(drI9.l2E;A~D<PRK8LW%~~~~~~~~~"
def wild6 : List Nat := eval% b90List "z)f^@|f|1#;Krko~6G54b@JsX]V5=kX~$3y;;CaPV%7WCEe~=VlSHvzNydK>7z~47f?M>/Qe`f`+?~*>?.5<ESWgKH1W~$LHVeU:?K>Q[>l~h7KXlMgP(o;$~,HZd6>y@lM(~+Z{Xw6SzoA~*vjg[CF|W~_%<d:qE~&gjp}(~4h[u~^)~&~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
