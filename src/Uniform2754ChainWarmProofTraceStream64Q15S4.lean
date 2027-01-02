import Uniform2754ChainWarmProofTraceStream64Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "%Jx$oI]YKd&UEPz>PRPm>Yo~@>1'GN'b5za8i+R6S%nU`C~uy_c&O3,iZ5,e(&|DCG?k~SC&P;<Kq[OJ_U}LwH3JY~1$U='7yW}Ly76UVXal}~%Oav*tUd%?(GD#Vuuw~>2[QVe$&U3$'=pZ#~%5BLP%Br71)mTyp~~~~~~~~"
def low4 : List Nat := eval% b90List "%J=`NjKsL?m2]%n~%2ZQ3F%<jc5D.JE~%Gr$En*cPltZ1SV~$u#yw7I0Z5z;aj(~$>?Q@RY>G@^dM?)~V9ALN$[xE1[I=e~4V<uB2lU89b3af~6$wwy.aaga}D(~$6[/x>Ci`;0A~(':k'sy)U]~~~~~~"
def wild5 : List Nat := eval% b90List "(PbAe'+F8'qE(M5`~$42k0{&HUE[h4gx<~*Lpy'KN2AyhdplW~%).$ni:^3}ZFeD6~$?tC]vOHW#(B-YE~VKAVZ|BJqq9tv[~4Wzu7RUF@M&,><~6.b`f>gm9hY^9~$]/eD>|h-9r^~}D=c;o3MqM~t@Ucr8y?|~'9x8glrG~1S[rIC~DfYD~Ra~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
