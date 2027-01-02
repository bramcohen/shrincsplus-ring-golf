import Uniform2754ChainWarmProofTraceStream32Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "(D%Lo1N,h{w^9Hu8np3MZnC~_k{;Z6TgNYcSfDNyNn4rPU~$e>YKj&E?9/jzjqB[.gPhS~le(aLX|6$uwhJlWHQU@<~3lS2vMj}(wZjMwU7LBW~%(PS@]:u6mYY5Y=}nO~3Y=)xnQz2#Odc}lm~u$6*/J>X=Ae4]V~~~~~"
def low4 : List Nat := eval% b90List "&CW4Pc6jgWW9@O~&=`t42Ax$2@Z'B~%`MB$kXqYJ_<''~%?wxM9pmR#uz(s~$`gPuubgtoChU_~$1,LC;=piT#eC>~E*^4^_%<y2Fes~)?2|ChM?H7sN'~:M;oDkhhQ4N~YQr*pfss(~~~"
def wild5 : List Nat := eval% b90List "H$Q$7li5;Igfj7'~*B^62CQLURvh/Ul~Da)Z$V>y}SgD}/~&?[xzom6S>l<8R~$job(riy_/'TDn~$2H=]f|y)jwT*.~E6L8;M3,cjMvb~)?r.Hrm<oAgd3~=,g2wvWvz2G~)Kdcmk_yw#~(Gm.x9m:H~.@k*sxZ~+n95*"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
