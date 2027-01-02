import Uniform2754ChainWarmProofTraceStream64Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "%7T&TT}QAH/p|:Ua#vCtNHLbb)~9NrmC'sTo*+X]FfNfA>rV:@fv~[O5K^lB.5S>2|CMN5z9ecQVh~<eqmyi>_eaCwnXyEdc3?WXI~(T0>[sEQoFb<u-FrVXTes(~cs^f=/'DflZ;*NQA4oO`~(AQ(u<WVE)%T0;9_USb~>DnPljN}N_fJA}XhA~$)t&>?Zoa?rz$A}J~%+9v+3Jw+vq&_5~~~"
def low2 : List Nat := eval% b90List "YsC*9{b:0-M/4c~q}8O|q;:7m2CsW~u,a-E_);vDsTB;~f1LYxd$J7UQ{[`~VwdCtm[1_5})P/~S{0uDtc2aQ`;tn~7N5=2U<(H6Mlzm~.,T(fKQyQa6r1G~%1dBFyCtWa76BQ~:M)e7dnnnY^#~~~"
def wild3 : List Nat := eval% b90List "$O)3qD5}gYTW.C=Oc(~QFi&71}@U*Uu`$h-o~&ZmO]]d]4x6lPD0u;~=eM5z,ci6C)bFn,k~&|wFm=|gf^E.9:[_~RPBOOJQN<5q?_Yj~'ZH^mc^m#/dbo,W~G[&[sU'BJaWe-<~&9RPJ(z#xf3fM]~%b'[6(Tq)k%6T~%;>E./rs#r%:~'I<{f|<),&~&q=ONP'I"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
