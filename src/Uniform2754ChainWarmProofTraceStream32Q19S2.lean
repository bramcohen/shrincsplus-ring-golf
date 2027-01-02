import Uniform2754ChainWarmProofTraceStream32Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ">N9.U#+(%A.&5rco6R/f]P:xYL~&nfG>Hwsyo^Mf$^W]RoEVB=v/:~.<,U&G(Zt9jJH%>sbo>{KS'zt~+;D):<;sq@y][aI*QTI@WW/h~&,gyN^e(}r1xghQDUJv+F]i~fb/[(JPp&=7_l7>Ft_G@R~.0&7dVCpV)/}{H6fc)>&~$E;7mznWB:=?1*pP*i9~.js8{;s@?xde{8Kt>~n:di<b}D}u9YA.F~~~~~~~~~~"
def low2 : List Nat := eval% b90List "c.sxp?<azTr*g%~a0'*aN=YwupuvZ~^]<f;Al)v()Eh]~Xl{.-rb@E,yQ$E~HB0v-)CVtaKUv=~DH,?YJ[80r67)t~6U3Gvtf#az)Wz5~2L`/;F:G=Q&syD~);IMBoIZCyb_+8~d-avgoBch$)5Z~~~~~~~~~~"
def wild3 : List Nat := eval% b90List "^knFymAJMkuNR@SZ(uc~<bbd@GAG4-15nC.T6pl~%OY9[O)H(V$0jyf^bhH~9F2TOYKF7;T]1ZdzdB~&H>iq.d.?sbrRzcWrq~K;N&.n0-8l=ia)Y&0~&i>eC<RSqpg%|4SP9~8|tW?A-T)'_d50=u~xluMU$b:q;M?tc;~%/TH&XFM|_HHW<(~%*0V^VpmgCRgE7~4IP;-'*tKo)n~$=RZ+R8M@az~)r-czg_Pf~?TOf)%`~$$)':f~%F<)~&{~%~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
