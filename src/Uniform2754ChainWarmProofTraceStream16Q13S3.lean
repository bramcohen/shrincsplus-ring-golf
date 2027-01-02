import Uniform2754ChainWarmProofTraceStream16Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "&Kz:#ajo3s{RS2C?V]qiLo+9x~Jv3vG5u7eJ]C_-H+@ijJ$PbT~$5amIErt:?<RsNi_|[t*CTJ^~_)/}6rrGg9:dey&HZ>@l0_~2KWwu|wcVbZCa3(RyBWO7~%I{QPE&&RJH-Qt_:%8@q~9rGui)@%Z)6bsZWxWV~$_TH+G]qK@B)4Xl:K~*ckEz'YXHa-|9yY~6XD[Y9b9y%cIN~~~~"
def low3 : List Nat := eval% b90List "$zf'(TBvWj/3;C~%%%YfGs]l|iq/3~%')?=;w4IW%RhT~$80mc[+9kmY[2W~y>5gXV6sJF7ku~$#`9Hlsl=(x{em~[]Liv?T&T0KEi~BU-T3+D8T&5ZC~%f1Ew@iE*.;Bx~$?x6dEO]j%,_~~~~"
def wild4 : List Nat := eval% b90List "@pqU;ZRFug&m21c3]~*euT7>FMW+{c%Hs)&~KTapUq&ubbx[|*X4~%5PeJh|G=GVy&(t]~=ncUe|1XR=}F=hE~&PP=1v_^=H=B%,M~@}uGxaLYC|Mg'7~%9=&.<zvr4x2^&~-#W_;A,P<Nf;j~4W[%&Sv$a$H[~2=*Ce_Ro[+y~ORqir[fZy~qFh}MoE~`o:8c"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
