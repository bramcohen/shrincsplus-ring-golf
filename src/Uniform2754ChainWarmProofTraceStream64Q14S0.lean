import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,14,1,62889912767650867644102414,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~8l@H)hHhHa_}_~%.:0ZAdI{ZdY>F~%NMdu(zf;gdMoP~$5.Y5i5*M23j1~$OoLYl9hAv|~qk:Il@r$"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%U1Mi0&>^+V*dFF3w5oUm7cGvJvr>~X<%4,Bj@Qh3OT5I5%T>$.,|:h;IL~$I/4tr@-Y[F_J(Xnv8HKs0T..XyF~yVc)i@8`r#vef%aH%]fl.7D&(}~@%6|[(s<dMI&Vd.7CT)UKA*Mn~):L+oKUyTY[,+j&/+[@UYBES~y'2u>1ly?h@(+EDW`&/0Dx~,Fmqrg'7Z8}2=QvSraZ6C~ilpmM|[W%z(./._)azm~'?au&L-2x}szn.Z9;Y~4nsK=g<|lVvIS(E?~U]-Bh^U;]XD>6G~~~"
def low0 : List Nat := eval% b90List "~~~~~~*#vS&PIocZLTZI~<RCdWAiMvLiFc~$ey,vrHqZ@@la*~$_0m8s?;_&Sg]M~~~~~"
def wild1 : List Nat := eval% b90List "%rz2A{+d+=1l-[9#B2kG~&{*7J/Wa900$D;^9aR4<~%J&vo+b#lU='7`}&T@Z%~rg<.)<t$o=5cu$3H^Mu~5GSnY^Nwb`$.yoXmS-(~%x#B@JI8mj{&@v8|gr7~@5uQHYy0RU6xZw6n,o~%7Ar{?GGxF4xs{E%^,~-&oq@Z5mZwK(xahMS~=E[qD'rr85An*R0O~@3``cqL>$EhY*p-~$2z})h4*0?7=8v~%rawN,v@+BQ%~'8=``d=ZTy~%p`3g}Ed"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
