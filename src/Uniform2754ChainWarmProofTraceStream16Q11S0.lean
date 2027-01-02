import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,11,1,491755605038913306535770,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "4+O[{[9V@SLv//f:yH0DoETO[][L;~)>7j^)oplAR0K;z$u^`Miot>'}EAh~=cMEjGd4JQfT)<d$h?/4>fu6r%]`~N^')uZYvP}502b*5uqSJTRzfF'i~Jj,`dS^Ho3Y{*QVX:k@DWLvd]z~:F2/Fz[zH/YZou#]Tm6k`'@%&~+gMlgRy>oJYaNlb?B.,9=bRm~%DJ{heT9N$`gOY'my+H+VbD~K$L>QrzQV3yiXb}lQ{F3H~'hE4R^1)y}T]pR4h953o~Ba3(KH|p+MQJ659|Lm~$#>:0;e`.]WlO(ozs"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "'H4'5bc;j)s&OTizFkP~)]pp04F7%GV'0)bOhpv~'KIpHs^l0iB2V7$Uv|v~$g#EBgTreIA^^D5:KT2~KHrz^Fuk<%S45^/Yzs~)kBX[Sy^y=v><Lte9#~l>)q=1:YE`C;[Sh(f~(_R34]Kx%P'/gegC(~=L1ltOap/.IR(IJ/~eIRD4E8<)'Oz67v~gLZ?no7?HS2wr9~T`B#*{XF>'e="
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
