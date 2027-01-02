import Uniform2754ChainWarmProofTraceStream32Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ":jDQMi{[k/6/X>KUo%B^mxs]b)~&885mAH=fc5lv4=?F|K2yxc{P<~,C)kOzD1r%f3ibyN/G;|VgdBs~)Qe{y{IQsA137<mF*hAwuoyI~%>mO={o1)hu%U&GoSkcR,z[~QGdU+A]{RTzXt6=D(#bZD~*6{r/`ns[eDsvh`g`89_~nPm/fpJ(tN9k54|<SN~)OKVOQ_|jz6yAKgzG~HNS>QB0@Hw)7*U9~~~~~~~~~"
def low2 : List Nat := eval% b90List "BrI2#T$5F[fU|u~E'aE8[P.Q%1E|%~Cmh$]DiTrZxJ{k~AnbzKgb}2B05fJ~5Z]SHRL@6[u1vZ~6m0WUjv6bcbQK-~-e5XbH:J8nnU#l~*9f'FXQXL#s5a<~'CmX$UpPbX`x`T~=ymgMYr*IA/I)~~~~~~~~~"
def wild3 : List Nat := eval% b90List ">;gn4O<l#hIgYwqzJS^~.r#qII5MHPM]1Bu)#U,~$/Us0d]E5@wXyzdVZ/G~-.imj$nj6zCXSC)T|5~$T&?1ha9;oTnpo]p.4~572cuaLNpe=;[N>9/~$cQ.e^5F|`ct(KHxK~,xzCRmV'W-IQS0=Q~IAwlhnN+i[0VIVx~zoK8s7gct=f3qh~wwKvSQdqHnw}}~)|Cj+)OiCP0X~L&JwcC#<qd~%*G+AP9KM~*8p#l_k~5Tl8g~D$?~I~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
