import Uniform2754ChainWarmProofTraceStream16Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ")To|Lz,{SK%tZ8(rRo+jU(kUVk#l~$'w=@;P|)*vWE_Syho;Zfp/0N14f~%P*jEX<2eFXG@d.&fj=;EhqPDA.~$*^Hk>2{mdn['xC.rw9sWRykK[~7tHiGxU;AM8MIXDt`;nX;*(V~%K{]?wsdm'$Wt9DPAjfMlFy~5iYI1lK**3qUmD/wVv*zq~$#hF8Ad(y=;%Vjz:h1.2~&[LGw{mXm4*9da+ERy~,(mPY0eV13_>#x3N~~~~"
def low1 : List Nat := eval% b90List "~~~&#w4QN/es0_*p~~&^Fuiy'(|RrIH~/S&qc1PS?&@N,~0Hv:IX?8SB{O3~1^%aTy+)lrDH]~'?ej'l+9V8Y{.~~~~"
def wild2 : List Nat := eval% b90List ";<X]J4$0bbrzP.fH//>~8z8'ucj(IM3kWm1j0e;~+{0*cK0/z8RA3),=F2w~%[ch|HzIua'E'ZzgH#u~Q|X:8n@mN>mUm0J&6C~)6,Qp}h}__MQ{obbNR~Wlybh+2DavU_.ehgK~&CY)b]Y9fVv[5<<1x~0h4,@Cd$jhXUq=52~@?_/c'@VEY.Ij5.~>ET^NZ*8tzQE,W~o@<@g(8t&AzS~$Gzmpio+XmI~$)&9|g]zV"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
