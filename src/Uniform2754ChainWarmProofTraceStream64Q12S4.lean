import Uniform2754ChainWarmProofTraceStream64Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$Ex&GRd(lR$t`yGvKO@y6V7~3.1Z*P;gSaENrU%V1#Aqfa~KC.g^iez.Z[y/@L|BKo7?~6DrvX2'J#UGS7H:oBmmx~'&P&S1l%iVffw6[b0(A~RlhOAWJevn5*C}Ldq~&{47(&(N$DYhig8?~6wC[ghDAmv16OI~~~~~"
def low4 : List Nat := eval% b90List "$:/nZwUpaxcHU92~$6<nc4%pW77Yl+P~lz<raMAi+qxd3e~l1wXVVw;e2Pzp7~PcToRTL,x}aEo0~@@W_N(X}]TymBP~%h4c,)m?aZMbQ3~$ZR3SRU|>SX2)~(fy<#vt[x'M~1`FuKbXGu~~~"
def wild5 : List Nat := eval% b90List "02se^MSM_UI/@WV~&QUPCn+NIl1I_0+~wqGA;Ao*riroyX~lX@xYO?`v2Q,01~PfgM>{w|sj<C3M~@@w`_zk/;_6xI3~%h7OLQ?f:Q**=1~$Zc/9I'C]986;~)IDOeR#L=3R~$_09[>5{A4~$FDPh6s9Y~%^dK^5M~%;J*9"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
