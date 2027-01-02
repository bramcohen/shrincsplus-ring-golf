import Uniform2754ChainWarmProofTraceStream64Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "VIXWlo1)AzUow*KEiE[^}r_Ta$M~)yk+J_[.OdA`lmS/R=V'JOBc^2+~365i1zzxg)EiXZ@GcpdY.oI7<m~*>icsGrMN7F$d7zFeoYDt,2C'~$f4+'pvnY]4zxw$[F/m&JFI3~:L*vUX%IX683d3[gcZw`3g~%6Tp#b6C`X.M_#kwf?T64~1e.<2:5|.(q6OG/:LjY~bziDn5m^7p@N@i*iw~%9iTql*8S;,p[hzP~~~~~"
def low1 : List Nat := eval% b90List "TgkU#&@FJl[yp/~L0kuh'=>k8cSZ_~Q{sOaaLRC#=P.S~Xk*pt|&?><{W]%~smYncA^2&f3KKQ~Nok5AK/lxj(1hx~QEI(uA/s<+8Q5V~7vir9.oCBPY>dh~2aHVqnke^4#GfF~&2|4YYRr(z:%VS~~~~~"
def wild2 : List Nat := eval% b90List "A=Ob}yR3Hs?p,R%%}jA~3eqg7R*r4gwH:QJ]tn_~%e9TyqA3ZrQEH$+J<`w~UWl/F:yiK}ItHm>wSo~,:DpfcFlmeocZ/U(MR~$9NEI%k$KTC=jXET;(~.D$/.LoZwsmRcs8'4~`awZfkDs39+XvO}$~%U$]<Ap^,3;>{N2p~(c/gK#_f;_5%FU]~(>o=mSm9kP`H*t~7g7(qchQ=oy(~UHNxv?=+w/~o[A./p;+~WKscT1"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
