import Uniform2754ChainWarmProofTraceStream32Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$;i34:vQE>{A%4aqehHINqO}(,BZ~3Ic/@Ov3^8;MJR%YXNJ}DQA3#=a~GrBVDg30[Hy}BmnggRDRe$=cDM~3S.0O:;@^J;{4F[?BfNNP]G.Q~&WQnyZ/q;t*88zURv&fOnW^W~M5J8VU6J1OSV2yXZ+_.o[_~&`N8Da)6PXy{)a2Dkssg-~7&a1;9H{?AS92b1$lyW~qj@}gj:IkkW7#E:%&~%AO3Cmgq@z0ch8vG~~~~"
def low1 : List Nat := eval% b90List "~~'mrAlcj$JX&m-~(D*7JKKG+R)#+~.bO./c.x94/Wt~Au/}=_^l&:>3(~,uu<W2B^1#r`F~Dn?.k/>2D]eFi~;_73AO.v9l42X~+Kz:{%?racWKM~~~~"
def wild2 : List Nat := eval% b90List "*N`Qp.=-ID(644#0Nx;~(I0eYJFJ<JGcla`l+Po~$j=xWC`4'$9Sv->c1't~No6pEVWNs>D{&H0^?6~+T##pR=M,B<cxGeaO0~$0Z#Cv4U{7*@@x_$N[~,dYiOgTOe:sNP;S?/~[YWB3Va[2IT5Ra<b~%HN11Z1t?O%b2+ZE~(Hsus-dQ8LA@tmR~(,4NJ.l3%l/Bwj~1b[4srt/U'Iu~<:w[<rU;gK~6^Ks.1P2"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
