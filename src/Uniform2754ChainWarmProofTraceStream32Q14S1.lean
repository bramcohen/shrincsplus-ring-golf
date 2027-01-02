import Uniform2754ChainWarmProofTraceStream32Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$NV9$+:MF1)<N&uIkRxsSmoXKd]A~6Uf<Ei6@W$%k=MI'4B2>d@[Ld&B~P5R;Pfg5lxz3KGnl%irfQ{91Z|~8s%qcp6>`4iKTVAi.q|.afc*M~(3cr((S97_vB%Cj%F0F,;.zf~gXE_i[]*n|uKN[N3_bEBC7~)XaW%*zo<aS-.FEh/Lu@O~L'Boa/?uzD2`TMq(8y%~%(NR+hBmsn12(m$z1H~)^@^OR=mc0+^MF@#~~~~~"
def low1 : List Nat := eval% b90List "63p&`qK+wr5BU~Caa2k`M=ZK+EM~C%0qHx=tpp^xJ~K|xAnj^f;I|`J~Q;Ch$,34mm8Ms~T3+jhT2YisEs]~$#h5,nK.lH/_2v~h5A/*A]]#BC6x~NK>e&:dp+yH+k~(jDy6bj:e|F1k~~~~~"
def wild2 : List Nat := eval% b90List "<*opv'fS]P1gJ:j7wQ<~5DRAj%3cGhzn*HM?zte~).K=_mYQzp/iW+jagE`~$aJ`@3^dd;sF3cbE.)'~@T+9#7B4Wl[JlM$d1>~&|K&xIJtr<k6oS6P=d~D[um:]jjv)JG[>F|z~%2}VRj<)S9I9/G|M,~+DYj%R[xq)0:IHAQ~5mW?hAwjU|6'?GW~4n2)_L[Ho@v_jI~gw=aE=B8<sli~$ww+/HtNE[9~%|eT6m7sL~%,S*60u"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
