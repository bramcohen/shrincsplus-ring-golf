import Uniform2754ChainWarmProofTraceStream16Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "%*U`J{<WU%6@O6yo.p|F+&~:nVx1:lW]%+i.}A*$|nJe~d9Df:Ua}C)Vf-5t>2An/~D.sj{S{`+Nh7GJn-.XF~+3+R*37f+uf=zHXd^o~$61Py0`8XitFWI>JI~-e,YI#iRbRH_B=G~_o#;(GVH%DGRq~~~~~~"
def low5 : List Nat := eval% b90List "%0*bBhxm]gw]#3~%X0eQ&0(wUS}xo~$aF}6Gd*e+`$2Z~$'TCI},OR6-d@x~eQklfYT#}Jo]<~?F9%$rYMwTI|W~,C'd/`9lwx]cH~(B?M3THe;-8z~:?QR1eMW^H~jG&p:Ia8~~~~"
def wild6 : List Nat := eval% b90List "$6C$I`_EKZ:8Y0$~::o`5UlY_,]-P]~%XH|L7FT?rtA^w~$)d2[yND3<Yrlz~ec^}9`f5N>4X6~?H=|S2=*_AydG~,C8m'vw)>]jK3~(CHg+z*bvB/`~>T72*C=7#{~-9XGlZ8JF~+u_%55Z1~<s%5u7~Oqd*~F4"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
