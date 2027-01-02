import Uniform2754ChainWarmProofTraceStream32Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "-66e285tBEW{9s.tNI|jUPmGP4~$5d|$JTG`+MNez=_B<(t{alHRe~&0D,d@*juBpj_^E*Y8tn?W/A}~$X;?g.PU&U]7'8yIG`r=Vk<|~Ep4,ee3r92q9@_SR^15z#e~(,^;E;J]=[;wH%te}{LpU~Of.8&jF>WuP)jWdSJ+$~&%pL<+W-VQj@c,'FM{~0/>8z?cLew23DJoc~JEzQCKtm%kL;e[~~~~"
def low2 : List Nat := eval% b90List "%#ITfD8sc1*{gw~%S1d_#h.>.wXD|~%hw-;OW$F^l{pw~%i$.#:S,9{DSE0~%}@Bn.4^zk_Lq(~$]z3_I.r*Y(wAo~$8YclEVB-qxTIl~hiD*@6VzGIbu|~;HIG+BCgcU}OG~'/suO4dpzVkm9~~~~"
def wild3 : List Nat := eval% b90List "2N16p:fBwW3sX7`l6y~)U,U,ahJ&G0K{'oOTJ~X=_)`3};SSL0qD;U)~'|Y1P{68S?Z`z)M&2~h9r[#5Nn-;V$KPZd~+yZUNr+UHZ1Xpu'I~o>u0%[|qPtrc:EX~'rg:BwXPa*Ry7,d~5xP*K]bEI(SY%s~Px(/ZzM&R$L=a~J>_2[/4^tFE#~$;'&@uPRFl8~%4LMc'4/-~$d[7p-n"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
