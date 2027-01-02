import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,13,1,768205702724696430747035,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "2&`&=^MorFR_TL:N)J^+zee)A/=17~)A:-`eSiZ1S]w|Jd9`X]8I(?VRgV*~@/sT,18Y;0}E%4$8PI%|I=8zGc3k~]h?*cqApZTK?X5pgYgAT:W(>:$C~e>yk;yi:'b%Ewb3P)._F.Dxd`r~SVC-`e}SjfP0VPG0V7()6[QZ{~<K4'E99#Mh[s2{&ecKZ=E]z$~,c222[9#fw'd6u@%l7%A(&c~%dv$Xk}5mdSkH<*9z4HaFf~U7OhT%c1>NPN+B.5wk2z~*BJt>b*b@7dxZ5:iqi1~eTe_`d>;iN|$]K&im~&yT7bsa_^>N(#<_N~,p`IYw.NWB`8*Q"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "jHR4ZKmhe@4/VkOU&##~$3E$Q@9v6kzl29f{oi@s~kT]/UxGK`)hRX%I{0`q~?8Pz1we1v[Dvg-o%JZA~*8n%0M4Q}*qJ6#Im`NE~$:H=1ArwKHn&OfUOvny~0R29zl3b.:Sb.>kb?|~$*b0tSIm;)+1KouFro~'}`j]0/%{lW[VYt@&~/yLV5(9=0nz,d?7O~0fEK{B$R5$rX7W9~@ORnbA/1R29$5~I(jux#Pf>/B~9F}^8=l){"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
