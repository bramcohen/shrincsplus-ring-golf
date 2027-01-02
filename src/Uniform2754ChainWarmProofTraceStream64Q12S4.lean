import Uniform2754ChainWarmProofTraceStream64Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$Ex&GRd(lR$t`yGvKO@y6V7~3.1Z*P;gSaENrU%V1#Aqfa~KC.g^iez.Z[y/@L|BKo7?~6DrvX2'J#UGS7H:oBmmx~'&P&S1l%iVffw6[b0(A~RlhOAWJevn5*C}Ldq~&{47(&(N$DYhig8?~6wC[ghDAmv16OI~~~~~"
private def l4 : List Nat := eval% b90List "$:/nZwUpaxcHU92~$6<nc4%pW77Yl+P~lz<raMAi+qxd3e~l1wXVVw;e2Pzp7~PcToRTL,x}aEo0~@@W_N(X}]TymBP~%h4c,)m?aZMbQ3~$ZR3SRU|>SX2)~(fy<#vt[x'M~1`FuKbXGu~~~"
private def z5 : List Nat := eval% b90List "02se^MSM_UI/@WV~&QUPCn+NIl1I_0+~wqGA;Ao*riroyX~lX@xYO?`v2Q,01~PfgM>{w|sj<C3M~@@w`_zk/;_6xI3~%h7OLQ?f:Q**=1~$Zc/9I'C]986;~)IDOeR#L=3R~$_09[>5{A4~$FDPh6s9Y~%^dK^5M~%;J*9"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
