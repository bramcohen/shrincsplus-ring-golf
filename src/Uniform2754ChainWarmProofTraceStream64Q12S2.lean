import Uniform2754ChainWarmProofTraceStream64Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "%y7tTMnhF/014HZNxc&%;o8VUb~AGwG*bGfc7fs/FZ?2mFTobxN7~n&{;|faF]c?9/U=[;=+?tRkx~Du>lL^|1h:]U/)aS7u)JGdG~*$0,[_0r]z4eE4NwkUqvvE~s}Q0T$$%O2na)J$@g|st~)S%KA(0Iep`RW{frW{M~DfF=$=f7J(BpxoAFL~$<>:u(+,HT,6.wde~%I;aT2)D4riZfc~~~"
def low2 : List Nat := eval% b90List "dM)ZYnN>s5/2rs~$$4FEbDX0Jj<f_%~$'k(kR8ouR+Z@mT~qPo#:cj;&HEM6`~a'@==,`;VM^J}`~][QFJ_f%seDB}Y~;a`ui}Mv(p=73{~0ozigKmIygCl#C~%P_1vun>>1yWpJ~>Sgx7<YaVXm8~~~"
def wild3 : List Nat := eval% b90List "$l?mw|EjIL|`RvR;:e~[NbG9.d)KE63=W09y~'A;a_6jmI2pb$2[>{~CYir+kHZ7fN_7V4d~'dcL8eTs:j5AKqTu~[TeI]^[[%@7ou,S~(GD3nh'5KLoY]qm~NB{8`KhB'xBUbE~&hPW8GPE*cWyaP~&)cs03tZbm_gf~%VLW(lnjtl22~'tS1mR;[Jy~'3EF,_H1"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
