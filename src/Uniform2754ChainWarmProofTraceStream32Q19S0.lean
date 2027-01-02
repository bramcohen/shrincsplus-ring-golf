import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,19,1,17101809867907415414443072,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~Pbvv[]m``0Z^K~'W4H}gbsiRzfd~D[VMWb,e-etG~*F0vczgN34b^u~L=kiK:f.L:b4$~$DhCZ:<:QXp+5~I2C-dX`cg*z|f~%PN2oGa39U(eQ~0K-w]a3Za3j~Y$*]wfiN#~$bt|:%y1~&%0XbW~%T4?"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ",c/Nrx&f5/6lxDLZj^g{%7PExbGEV~&[V]JFP.B/d*KSKlVVVVLr=@`rmEl~1I5Rcx%'L|[FE.-]zbwkka.9@Tud~:DOFn,04CKg5Mc<9MgciYQ)FwHq~8_Es}PWnBXf_-dMA`[$4PL7U:&~0WEv[tK=RC+7Almq|{*apq5[(~):k-6h2)AJd3F('&':q]A&2'~%78(9G$Rk)EP)=Q|@^ZMReE~[9A{4D8;>x-mDY^MPpx9,~/bZza}N'`NTM(A;1RYrQ~%?z9>}4M9Tq_QlFH8`Q~B'*_JP5+qQ`%gq]nB~&fMJfUtLv)fpoo0#~C2GdqjW@y.ML8>~~~~~~"
def low0 : List Nat := eval% b90List "G$K_(u95EKbEW~V><g<6c_aTeZ6~$J5QaC[p%u%nci~%5{WQz5{HoRa2O~IJbF(_02^SwUR~$|k-=}t)4JXj0T~?##_yYtD[K,v7~$<e=;/vNgxjt]O~.}>5$hl6>^&{i~$7VhW;Nt:#*G<~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$8myz|5AexgC)L=FwdR9A~$zm-Vg<uyWr8{r4Ht{Y_-~$Ejr-*7)iV,T`qxBEX]Yf~Vl%fAdb;^u5x5o$9kcU^~1%BN>etC(H+M%0RSs;x?~%XKt>^5k84rNtct+RM%5~@vNak,qM74la.BH-1Ll~%Zr$q|YkbuN<pw=y*DQ~0GHDYKu=|PCYm7fez+~J3Q*<QcQ[[E{G($h+~R:Sbf{0xIDqCH8*W~&q,#i0??ZVZ<OF*~9Z<1z}]o'oDrT~$2:xK:FaIUG<~';8<)Yz;Ma~.zle+mID~;q`t/f~G,N%~Cf~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
