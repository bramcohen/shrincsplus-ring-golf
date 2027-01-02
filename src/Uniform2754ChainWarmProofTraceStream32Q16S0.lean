import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,16,1,3914122112914903339345742,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~&&Voo6/d}h314~.$m$|kl?0vRIJ~(NA2%@Bw7uVzh~%@_f#(H64:mX~(#=#)nC@gR~(%DJ5bEk"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "*YDG|)z1WiYsuu&vEx+{tMByw&b66~%[>CowRY5J&.j8t:1nSEoG_Ef4Mz4~,KdsCdn+Y.y}{`d/VTH7VI%A2wjI~0%@0jf=XV@1EaQ=`nyjx_bDPZ^l~,yRH,1:t>Ugr5t'(x[fb`FTXAP~(%c}[;],(.([I)e9jf9}z(`[z~$nml#@nH>nUo3ZFN@$`dttqr~P1vx)(a<+wz3V>g[rc:bWa~,S8R*@PC/JoQ:6uWg><.5~$V,1Um-`w(o%Z|jjSE'*~5*Whr4Mdzn<Qgh16Cc~$kC=4;q^x>{QjsL)p~/0c)9bT8do^bK*3~Z,PVwl&kaq`|_~~~"
def low0 : List Nat := eval% b90List "~~~~~~~/Wd_LRd=cfn/d~%g{IdSl(S0:B9~>pd)9f;3bnV-~~~~~~~"
def wild1 : List Nat := eval% b90List "-lSZG50/3X2nU[i.E3fx~4'rhy+bqEPmj@T4;II$b~/#{^)8;kw[1WwyuDpPsU~'{bE67>DpHK@$=a(.NcA~$AwAN^c,A)K+$b*Z2cHT~9>K{C7,J_R[{#U8bcsl~%pPUd/x?N,JL[{N9-zC~9FDiNgTIHGi8tu7LrD~$;#LpwW?_NY7^5W$V{~&`oA@@=FN^^A*wK'K~'C^5dmfCi=m;I@?8~8f}ajQC@%,yR?=~u'WdH9#yEV#1~%J-%lJ}er%9~'Q1s0|m1@~(/3Qf-5~%cZfq"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
