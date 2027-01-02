import Uniform2754ChainWarmProofTraceStream16Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "?WCN?okcGGXgu?YtF[UO9`E[(e~&9`-at,VX*P<Ys*YG[gMlyz-3s~+6DGqsnZHoW@cYwlFy9%oVt9q~&ZKt3#78do=//Gh{0<)V$*=k~fhZK[,/`r$;ynfz35_{<k/~*}bgaA}xQ/.?:$Wf0nrPk~Z+|%|ssv4Y#H3Cq2a3w~%kNRr3[w*RQic0#8Sp~+K[(5gM/GvXb*yyR~3.%cPk4AM2HjQK~~"
def low2 : List Nat := eval% b90List "~~~~~$zNvuKuw2+ENf~2RklO6*Lzrm%i~0f9M?Na+:9x]1~(uyG*JPS6iwrq~$Xz@.3+=-Ihxo~~"
def wild3 : List Nat := eval% b90List "%N?)s8a0W#V*V.>V9D~$+?bFkvHyh`]wo'SEg~+x4E?W,xNTpYzmTt>~ogNsYGx|5UG9.F$9~.WnAC2JHe6A.k_.M~$QhO)[H8?gTxCdwd~/i9T`20`E3xUz)t~n>a%Lx{?C_*]Vj~&6a+-tXa07#v^l~+[3#:}DKv?:rs~)Qc_wsD0c#OO~)JYQU22O#u"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
