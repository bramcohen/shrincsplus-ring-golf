import Uniform2754ChainWarmProofTraceStream32Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "7JOC5mv=_y.S*MUP(sJi?p'dxJ~%d(5mo=A$e0|x=j2ai/X*Jix-X~*bI?`pctOi+wOMMjm(15CM.<t~()m(&1dHXs<oKk5%C@.U2c^;~$ao@)5j}{H[z_{cP.wSnfhc~BYKfMZ{e|#d4MVr/t2Bwp~'Tm'm,6zr]U@r#c>Lt'R~N26k_.Ph'?X<(yZl/)~&IW)}b<WCFJC-=Y8w~4yCdq|J|.oz5>nr~~~~~~~~"
def low2 : List Nat := eval% b90List "6gTKmgwh9JHfOl~88iZO'cE]:?;oX~86)Im_jVb%:U]U~1mTxc?iogqpOCI~0),vah2HpnYWjw~-xdfD4A.+m=/rd~*]M(xd21Kmx}Op~'bwRBmE1-K-GaF~%m0$[g^NR=<w28~-R)^yTkdp57ZI~~~~~~~~"
def wild3 : List Nat := eval% b90List ".up%*|HVyh+j4`9h3Dy~(10HU'fVH3&syX:BmpP~O(d7j(}t]l[[+E4U^S~'>vr39:Frt(v,r^tR8~_0#aN8Hu&p.6LaC0I~*go2D;E8uk}6L#P>@~e=w_,Y^VzY>>@1'/~'7TPdQ*IwmJk^`^u~3>1GsR>s|WnM5(g~Gm_slh*t^M8K]7~FEFC4X]'Ob[eq~%X'K<`zgUCNH~0-)DITPeeX~U.p|0f{A~$U-]3dO~&#@/s~&Vz~&"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
