import Uniform2754ChainWarmProofTraceStream64Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "?1q/ehD3WN0Ny=w+a&#EB:2}~&e:)wm79gOeJcB63N%yJIR9(~-F%wk7a)8n'6A$%;4Rk2|cG~)2;Zf2uq}.Jbyu_CvHK^f=~$l8}+B2aN>YVSE[J*sk2a~@0%P=$2f[^nJ(A#g+Mu~&U/EQ=4Y15tqKbEp]-~>|/*9[+3xTx{m-M>~$aYq$<0D$j)x-AB~~~~~~~"
def low3 : List Nat := eval% b90List "&8Z8hVGnSOA-vJT~&&MeZlLzp.FX3ru~%4-)zg.9eHxqEfE~%10@uDQ<qrV)P,i~$Uyu-1O{7@(dZW|~$7'gI(6U&w_)<4l~Z2qJv1KEccV-%'~0U2'N-hv1^'&(b~0QB$0fD06VJo.~ZkDF@m.1V;W~~~~~~"
def wild4 : List Nat := eval% b90List ";;nx+8u06&M:$9TD1~)&xJAov'usDxtRUkB~Ac>jdr(@B%fO)d%W~$S_st1?K`31Fe6};~6.B?+2g>?yXwxRS~&P<mXUDByTI_MSf~nCUt5af+9x>z,O~1kr'?2)?kguG/w~5<Sh7GJnBK3v;~.A@09S/$^KFT~-5g9uUN2VO9~S`fT_P)Y'~$pE%rN&:~'=1gBN~)([:~&z"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
