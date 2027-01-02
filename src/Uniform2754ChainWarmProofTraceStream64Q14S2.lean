import Uniform2754ChainWarmProofTraceStream64Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "&9vGC(h5c=2l2L#NJcrI^M?uyg~F.1`=][2Dn-%S#CCw]kVpuaCb~$%[OyLf@8^#1Y1DN0L%?,T0WD~TM&yYeiRX66+=p_i9=&<FLY~/r3#AL/:_sd+Ms^OVGKa|)~%&a`Lg{S>r;%0kN<Nd#'E~6YGXoJraBuUJoRvaZXn~$N=,'o>QGolnWo=.P7~*><`tLJS+60^h}Rv~9nofsu>%lyjeRE~~~~~"
def low2 : List Nat := eval% b90List "$f4W@=R&&B)aw?q~$_{Q$:Km:wRJ(u?~$]md^oF'CKydFZw~$gN2Rw67bX]q>QK~$;-zrN(Zu&tVF/L~}HX%si:0%-Gtz#~Y$>?e*UTUto|VY~73fZcoN5&ft7HE~(GrZ%fyBCZ/>>p~%j6{U>y;Yo$fA~~~~~"
def wild3 : List Nat := eval% b90List "8isupa8uS>`Jk[8)YH~*bYg5Y=6Y)Jw+Euq2&~ZX%17U4'$CbX3pdLe~'`Tq[)EYlP>8][MgK~b_jI::ua_j1.p,'I~+6cvR_cbN_1xUn*1~i`oPaKlY9unZi(r~'b8UFE.:^A`pcM-~9Ui.t`2lPsXae;~L;0<HLKy-b0H%~GJ&PV$W.L@_:~$TaX:j@ASVa~&}gSg&h|S~)5}e6?O~'GIwF"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
