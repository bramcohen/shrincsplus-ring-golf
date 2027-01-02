import Uniform2754ChainWarmProofTraceStream64Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "1,W[LtWvm[Y+LLj/h87}R;A/~$d@b(&l?k$RZO3eTP6cZz.A0~'O;,'vCc$9%@=0fpP7/Q');~%/&.,U4WMJ5oB(UjGlrYcy~N&MlUa%F.GuaS<u,AP5G~(dCA2xCr<m91Kg2u*J*~OQsdq%Lk,j)>tDYt6~%Z{0B4aQD|3xU{U>~*IiJ@Gsf#$bXMS~~~~"
def low3 : List Nat := eval% b90List "$/n:??afVoFMLN<~$*]}y]guy7tNmj`~s3ClZ+{%I^acCe~j_Ze7R4$>rLfEC~N9R1Jg,'@9c%@0~G>rOATT{:y[M,J~5w}r+3P4MzDKzV~$<JY<x2W,cu?-_~c{(v#EPCvo/%~$e)5m7ZSNr2~~~"
def wild4 : List Nat := eval% b90List "P@6mPxpc*]}5YLXf~-e6Y8i._7D|[/OJ:~WZ#i>lKK=#`t[qX~&8[%%l_Mo9G}Rs^~l/}CL6(|OBzhOm~K)>Ig2qfX`^8yi~6<YB{0U@36&?D.~$>N@^S4BcC(/w5~kk,>'C;sxt.i~64b|UX#L+1%~3@d-xOHdMX~Bv6^2Fux~>tMhd`"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
