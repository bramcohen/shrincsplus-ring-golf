import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "5zj>mV&lHp+Mi}1/LSoAok3~%BC?C?I^gO'WCW'srwYq9[M~)5jU=r<`E-j9R)k@4+7J92~%yg0@<TjB@8<cnk<@_a>|~_RD$[[#;nh/l`q}i9+f~*tIg4Qr&{usQ$82PtE~aE,j_1XnKCv52MiL~&YX+3yyJ]ERl1VQ~,pzlRs[o{D>GT~~~~"
def low4 : List Nat := eval% b90List "$Oz`>>we@b&QI;~$XG]wdlu@@D-]P~$,-N$<.i;9^G9o~xud48c-,5c<QL~Z^]1UODJb$jkx~RzO$*O]E)Iony~=>vE{5N%LA7j:~$rwGYcx55j6Mv~$%A=Ty*.awk3~%P9'?'p$Jc~~~"
def wild5 : List Nat := eval% b90List "$OCa>r/QZcafF%^6~>OpTK7%F-3FSPMW~$<w%e09VDgFIt+#~'ml,ZP6kX8K8]i~$(lpfVEFxfx'L$~X0e1_4ooF/]kT~=kSM<gHtGZ7Wo~$uf}mdM2T$7kG~$0/+:w6+wq`S~=['sse=[F8~9St($-rFg~O(e4(uI~IQmS4"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
