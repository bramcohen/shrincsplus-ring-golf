import Uniform2754ChainWarmProofTraceStream32Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "4?nwN<ZVw(AW[{n#iv+P_t&]1a~$}1*]ZtCK4u$$>1t/Pbm}O{?M.~(:.Er8JNy;k{63/2w{rx_rG9#~%nl.ZbO'Y(1[})5OW9E2U<i;~g4}Br0?r)e)lK/{pyL$lBn~.ZG1>1|z12oTOHEN`Vjw1~$0tKRL`>J`*j.h#O0K<)~*jSUitqSJiONnEOkF[~JDNj:R}7Zdj;YD$l~$Q,Yx|g{Ubb328;~~~~~"
def low2 : List Nat := eval% b90List ")^]O1{P#}P+s/f~*?)|760uhaHXRp~)s|[c4m;I|a17>~''@;8fUl{S5;rG~&gy3de{8:bMLeZ~&]fQ;oXyTkG]ud~%Htj1QFRCSZLSJ~$J$%k$KR=T,ePc~Lce#y6WqKt{P8~&IoQO4&re&}D@~~~~~"
def wild3 : List Nat := eval% b90List "f+c`5Mbx<{XG%nt5B=~?g>AvjckE<HwvebH<E~%Sz|'zn,aSL(ms*A:4~9G(<c,IuM}g7Ktt.E~&:w4,dZcF;ew9:SrE~J$upJ]Tq5/opq<&&~&UH@f:,P?|O:TS@&~8N3Z(PviG/MP#Sy~s/GDN5r:]{g](v~${dEG#4qr}|)NV~$m;AJ&T9D2F`)~)l7Ss+N=Z$,~50m+?og*q~>)mCbe_~6,/<1"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
