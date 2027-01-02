import Uniform2754ChainWarmProofTraceStream64Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "O]/TwKOwNQ.K},&q7(*@dmQe)o&~(rXrI+rER+f`&r.*]d<'C[u&v<H~0J3}1nx?rlkcjyOiv_.:1*f0iH~(RdmPNH_sXCok8W$e(G*AV?Eo~$5Z^|=rZWfp&QnqXhRP3KPm@~2$f@tN:h4Y{us$82`@[:)j~$8EY{T7a^/a,j}vs*oZNU~)bl&z&)o^:|2g_W4,{;~=zNl5]DxFEexKa}+O~k6t^94fd'0H6gc1~~~~"
def low1 : List Nat := eval% b90List "+5f@FL[#+rJBz[~.JLig8rSM}wBy+~1+SQfW3(,BIlL{~3t'3L#6%mN/9ye~8mX6kl+EM6g'J,~FUQjb|=NkPtj6{~>I3|X,'*NI]3yU~:%DJf{E2fOuH)K~*G3}Q=15{#C2*R~%B)o/`bb2vuzz7~~~~"
def wild2 : List Nat := eval% b90List "+fWBrZ+]]R9(/_?B+nj~'`W?uN?X*6S_nf/;4S]~kly|&0$xyDN%I];%k=~2F4rGac@J.*jb3,dNr~%a[vZ?+D?o|}7]{YG+~D#PzCepry>P6Edxt3~&#$aox.6rC/}k`;]@~5<rSJ}pSG6e4B){{~fcBmE20._z|2<st~$_oR?v>Ykw(I7.d~$REtPh16LULq{F~'=&l#u,Odoe0~*58zeNnYfJ~(M_gW`'s"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
