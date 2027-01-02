import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,15,1,2690730259613383279218683,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~cOzT`)p*R(ML~b`C7Zz7|S1NT~=6Q?=Z-1#)w~?1,Q}m@C#"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ")y3M3q]KX-^<T2@'/2bm7q4YCJ2.A~%@9o`1lfPpc|NRAFc2j5Q%2x}6[DY~+);Cr.2pe4f;WBy:4_m:t0li%.<$~-KC}IH(9SRO_68G/.CF:,|{9ki7~*GOIzT-^W$xEX$Wl_GncTUKQB[~&Jb+=6J)&.W(YkKOsdD`G5.KB~$/_{1PCo'yi='opFrMS|S0dK~<B9WVr5mkY#A4?}S7}P1rI~'hK6t;%pDS|(E+>yZ[UW/~a`1],5d'C;p+0ixbb`B~)iztwZ^J[jkH45_)tw~UGp&tR@)>[,i,2#j~&&J3V4/+eB*t1N>~-_uG36gPlxd(U~~"
def low0 : List Nat := eval% b90List "~~~~~~~~%rO;JhBf5iuli~&kF=@k(/w}1s#~~~~~~"
def wild1 : List Nat := eval% b90List "':K5*qB4X:GzuQ8}j%6G~)dZx#^q;*f2){&5nxwB0~'eH)7erKhv$z0>^6UQ`:~$z#oIKADAqv$@-rxJ%51~RO9*$ER=.cxmWu^eDD'~+gR3:o-{TK7GJ3t-Jm8~$-P^$W-_/eH(HkWi0:N~+hWhwmuhc+><9l#,3)~ORK<)F%4_h&.JxDQZ~$Iq]ppC's*D&n3TP5~$b(kg^mHh4{h,,|3~*)7:OHzBm#8X$n~87NhZ22:gKj*~N@Z)#do;Pv~XtA3g@3n~ApyJag"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
