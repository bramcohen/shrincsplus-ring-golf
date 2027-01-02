import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,16,1,122362323676743858473291740,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~dDoa5h:x$aVIv~)0p(%MuS}#.Q]~%fK%zrBmw5(/Q6~/j:9TXf$yGkEL~xcZX{VJ+:@Eif~$OW)beRqxO,7JJ~;%jij_0f[GR.%~_vn?n(d`;Tn~$0b$1_W1?s~$8A0em0I~Zv%>8"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&%nXJAaU_E[,`G&}W%ky@A2_X:l0V~gj(F<.BV^SE[4n3]O/xiG0cwPem^~$xa57ayhKl,87O.>2:q:oDN,w/hi~$Nf9$v&=Gv#`l|dVmR(pJ:#&+k3~X9a+jWe]R>`2'g]>UG4YO07zx~0fKYlY?`CzrgKJb97Eya(1:A~%R_dGCySrMj(gLb}'L-b0-*~BGlOr<`6I{{I*,qF5bu;Q~&@d_/Tdhy28PPA<]am`P~;cc/[i}e]rvo<.oH,;~$WhYDgYgzcsFIiAzJ~*)1-m|6sRd494Ao~~~~~"
def low0 : List Nat := eval% b90List "$#Nn[b_7sP#xXE~&XQ?go_|'H1wgj~*1wXM0t/=I]bLm~@F<Mn[#taBNvd;~%of_+Sk@@3*cY_~*QkE]w.b)U%d}E~'vyrk8$bv?:a7-~*+Zz`7Z7iG88=m~YR#uZiFwpQ-)5~S:A^BtLfqv&Xu~~~~~~~"
def wild1 : List Nat := eval% b90List "8%?]pDU^SR1^?6T30oF)~@&ZiKJo`%Sb+58P#ff$2~4osVjL20b=VtRhHj`K-M~)I7h}p}_.52(5#]Z,#C=~$PB@C-BSxAe;Cg$'E#Vr~8Xpnd*K+(T:CjD'f7hF~%F@tA2VTuuLjrR9F@=t~3IxNgOUceJ<e>XuT=d~n=lx:CRUu%X4;lK.S~%3)g$}Q'H,3kSkZ_X~%JQ3.Y*q7XOGHI@q~0,a/yT#D=40Trh~W`>mNR1nNg1{~$cLW:zW-M=A~&GQ3k(L*%~'2b[Fl<~%D84n"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
