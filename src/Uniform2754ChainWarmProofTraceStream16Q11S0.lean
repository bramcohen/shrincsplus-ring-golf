import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,11,1,491755605038913306535770,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "4+O[{[9V@SLv//f:yH0DoETO[][L;~)>7j^)oplAR0K;z$u^`Miot>'}EAh~=cMEjGd4JQfT)<d$h?/4>fu6r%]`~N^')uZYvP}502b*5uqSJTRzfF'i~Jj,`dS^Ho3Y{*QVX:k@DWLvd]z~:F2/Fz[zH/YZou#]Tm6k`'@%&~+gMlgRy>oJYaNlb?B.,9=bRm~%DJ{heT9N$`gOY'my+H+VbD~K$L>QrzQV3yiXb}lQ{F3H~'hE4R^1)y}T]pR4h953o~Ba3(KH|p+MQJ659|Lm~$#>:0;e`.]WlO(ozs"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "'H4'5bc;j)s&OTizFkP~)]pp04F7%GV'0)bOhpv~'KIpHs^l0iB2V7$Uv|v~$g#EBgTreIA^^D5:KT2~KHrz^Fuk<%S45^/Yzs~)kBX[Sy^y=v><Lte9#~l>)q=1:YE`C;[Sh(f~(_R34]Kx%P'/gegC(~=L1ltOap/.IR(IJ/~eIRD4E8<)'Oz67v~gLZ?no7?HS2wr9~T`B#*{XF>'e="
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
