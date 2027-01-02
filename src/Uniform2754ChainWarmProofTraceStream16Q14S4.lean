import Uniform2754ChainWarmProofTraceStream16Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "O>]wm+#1`H?8vCYtXp1muM[~(`$kY*E|I>]Z8LMpdHyMF^1~3IrgB%mu+|S&8mM.W?_XJ1~+Mlifjn?SG*v/IES7%UL<~%:p^K:9pXHL60XFz9z]N~DT.8::w4vPmqsCVp(o~&T0qNiP5Af.[LbydO~<8T@)zG.Eu&&98D~$8hg&1@QyadZVO~~~~~~"
def low4 : List Nat := eval% b90List "&?M_8i6]dbI8i]~%{nc^[sG]SG)X0~%}I1uH{Lt8yPGr~&,C[nQ|n`/IU#V~$XEb_j_bTO8Vws~$C*]N,y_x<&_g8~c_IN@2:W/igZ2~,ub0;b)p,*WCX~.&(3ekOr:mjA~G8iW.8tjqs~~~~~"
def wild5 : List Nat := eval% b90List "B6TGvEo?hUx5[Gbo~)Ln|]BX$t*TaRwtp~?i^G^N(p{}Bv9*Z~$#PJV%'lF('1T;2~/@^}2Wc6uVAm@%~%Yi@I$,*glP34N~n+)FDq:(W3FHT~.WfET%UMl/Fx%~0Y&N`xV7/zzP~))w&/HAHa,0~(@Hpi:D1D_~7|{(TkJ8~VL>CNw~qndZ~YH"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
