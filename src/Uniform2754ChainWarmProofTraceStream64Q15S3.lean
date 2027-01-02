import Uniform2754ChainWarmProofTraceStream64Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "HI7Yo[r/`HmOYmUds>Ds=:QD~'maIw8YOgXIrk^G=)VnW`[7B~1=?*xyiml}:xcL00M5A?Wq}~*l@,C`V<_&)<d9)B5&.(pJ~%:Zsu7AILtne;Er[Pq1xw~G]eM{F%@RdrqvQmVBYF~'>lW;C'Xl0]I>_EoL|~E*Qw)Bio:b26V=/j~${?`mVkeau;fJ}X~~~~~~~"
def low3 : List Nat := eval% b90List "&k6#tDF>t7HEq2+~&U8:{aN>XWAT'y(~%UwOj@zS|[V>OLy~%RPN.%h&uZP8sOP~$n}.zNE4@1Af@Sc~$J:vxF'+M75(Vp<~dlEwmR:*7XF(C3~3a9Oz5z9A_12ip~3LI'<UmqITTa[~cFW]R6=*CW&~~~~~~"
def wild4 : List Nat := eval% b90List "A%O&^=_pgShG:8Gh$~*84[?.#UVt*aW#o)s~H?66&h.]l:`Nw/0.~$n0tP+G`e(69/lfT~:DL$WR.9Gg]vw0/~'+W=fRKn6jNl=Yr~z|olOanS;ISvDJ~5,{6OfY*P*]F}a~8ug0l%pb>b9=q~0mxe7ssZP*lv~/HxiRZWu.+h~Y8/7hrb5G~$}vFO8qw~'SmMg*~);z$~'#"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
