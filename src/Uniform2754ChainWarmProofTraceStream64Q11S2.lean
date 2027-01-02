import Uniform2754ChainWarmProofTraceStream64Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$laPeq7^ZCMGYRSUL@`<_rA3%F~4Vq6?2q.dhZsm3{cF)G,<lyQB~M|;do/8s/CeHt.V{dq9REN_7~4ofy7]$e0bRprPo|T3yBD@Q~&JdGAybv$z]@[Y1rRX:SaE~Ep:-B/J[tldN|'$;,&+F~%PM[]&+%>>RoE<icg{]~-f=/fpiC/_;jqeA>$~AK;:5sU}SJ7xY:c~~~"
def low2 : List Nat := eval% b90List "0pi&B_}9c%v7+(~5_z?[c1M9}mAJU~4zQ;t;CQk&.E]8~7S)bF@-gQ+2vxt~Xm_AUKE<_=&'W}~IsDxV>EZ'uh-,.~7f2wd}hN_BfVBe~*<pR4MRtg03cJ9~Q<ZpL#}:}[g@@~(G;ShbJ>g=k`~~"
def wild3 : List Nat := eval% b90List ":9HpDt`_GTyUwJu+{~*ye.A=IOZU/Y79:JN~Z#{*f7CrIPKC>t[r~'KfCAvL_<ttG#dIJ~`;T.dN9.I[hW}oo~+9amMxKAn1`JGwW~zMir+-E}wxvB[[~.Rtl27M(rqC>aA~bS`yMpwIVZ3l8~L^iuw=rFR7<^~D_?DTr_^2/g~D0*9.<LaM"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
