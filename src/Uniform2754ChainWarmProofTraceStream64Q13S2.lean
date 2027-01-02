import Uniform2754ChainWarmProofTraceStream64Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "%cmUlD|G)^@+[sHj-`H;T#Q=QN~?>=6x^dd0W}pp]Iz17u&}P[:H~luN5FJRaknax6v<,Q[hC3RkN~G+iV5H4l|7F]m?szL77(zJg~+X'<6d?jF:V>Q`1=v5-)-K~$7m;{$Fe#X^W1N=osx$'V~-T<aP8w4ay%Jh7c_a9q~bv`KyU+:RlR;ci,JL~%zX,)v*yY1_FV__Y~)b;*F?c&81(=mc~~~~"
def low2 : List Nat := eval% b90List "$Y0.1`37Wsq9=mh~$afYoETI$m.wrfd~$LU8q6frlo`<4kb~|,wKuLQ|5T#eKE~pWc@rCaU[I;.GO~PaH%`[Rtx[(lUr~K5A&7&j;J%oB7f~7qh[-4KR-q;r<v~$clF)n{)Qx:izG~v]^O*y5j3jLt~~~~"
def wild3 : List Nat := eval% b90List ")>)M3#bv]$57$[LgC`~%5E=/<^[)@5GEWT'Nw~2c<9,IZhE63/<dMY#~$>FccW]^y.4I(O4T`~4P,]s:?wezLuH'Oi~%=jo+Nf7,dqXEleC~6e_-MIPl-Av?%)'~$N'7#kT&B+/ge-Y~)O7/s:lsqN^Da+~.[LJ[|nH,wQ'V~-)_9TO^c]J*l~@4f{X}1x-[~UOxz;mN7~JP9'HO"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
