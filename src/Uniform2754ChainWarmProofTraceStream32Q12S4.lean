import Uniform2754ChainWarmProofTraceStream32Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "(D%Lo1N,h{w^9Hu8np3MZnC~_k{;Z6TgNYcSfDNyNn4rPU~$e>YKj&E?9/jzjqB[.gPhS~le(aLX|6$uwhJlWHQU@<~3lS2vMj}(wZjMwU7LBW~%(PS@]:u6mYY5Y=}nO~3Y=)xnQz2#Odc}lm~u$6*/J>X=Ae4]V~~~~~"
private def l4 : List Nat := eval% b90List "&CW4Pc6jgWW9@O~&=`t42Ax$2@Z'B~%`MB$kXqYJ_<''~%?wxM9pmR#uz(s~$`gPuubgtoChU_~$1,LC;=piT#eC>~E*^4^_%<y2Fes~)?2|ChM?H7sN'~:M;oDkhhQ4N~YQr*pfss(~~~"
private def z5 : List Nat := eval% b90List "H$Q$7li5;Igfj7'~*B^62CQLURvh/Ul~Da)Z$V>y}SgD}/~&?[xzom6S>l<8R~$job(riy_/'TDn~$2H=]f|y)jwT*.~E6L8;M3,cjMvb~)?r.Hrm<oAgd3~=,g2wvWvz2G~)Kdcmk_yw#~(Gm.x9m:H~.@k*sxZ~+n95*"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
