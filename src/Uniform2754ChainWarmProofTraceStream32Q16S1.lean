import Uniform2754ChainWarmProofTraceStream32Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$yswZ5|z&}YT_cWLu.'c_z^;?iuN~=rm&Etp?lc,-+;)g+yDA-V0jn3y~eP;A8kt=_IcA2<q1MLI8$-<;af~G98xEmd)%i347IqK&T.w`em6B~-&xy$:u.b;JIL4NFe5c1/9@[~$ey$K'$<I;zZ7?WGl_2x+aZ~5Oihm5^R|;{nB1(ytJW,T~$X8u6&@lSncw1;=:H97T~,5t=q#;:[xr(d{=y4Z~J+p<1=S$:+n;[;OR~~~~~~~"
def low1 : List Nat := eval% b90List "%wATmP6rLE[DjJ~%jUwf0C2j^UFc-~%mn_tK?].0HrYu~&0Q..wTh?XnsJy~&@X{]^TW>i|2|v~'a31SBQ+L:JS9/~%N}/T0.KCDy#Q2~%0rtJ)]4iTgp)s~$2D3,(d[L+a+_.~JR=GL8x;zK>pR~~~~~~~"
def wild2 : List Nat := eval% b90List "%,ro3#tZ/4m^H+@gv%h5~$VYBre/APHZ5IkZb<S`]~SKhqP3V?lc9Y^F(t4)V~0FjNbp8A?:,;dT,5y8y~%ZXfKfp(iN7aZMNz/7<~Bja2;zcB-9iEa24h1[~%|Y:yD+bO5>@:b2Xq-~4GYF_RpEtUk,+MJ>3~g%n$`pKCx_tI9gPm~$a4&.qaAwCR<TL($~$YzBp@hRnx3%LJj~,*ihuN.0(+#.x~I>CTj%$e#+f~$>%&=+;-gw~%d{rgzvA~&OYCq4~%*%_"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
