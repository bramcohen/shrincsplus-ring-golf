import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,12,1,590516952251468455727555,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "6=2O)B.^%BWJ@K>KD6%S&z)h}r]$4~*Jr>6EL|T)|/<cT(b`;#)j,^a^I$Y~D,tg1y16D}p&XJaDt22Y6;H`yOC&~_1a(V`q[{WH]f*S{Wd98Xo$R';a~_}6w&F8|Qe,89sXOJ|5Z:]AP,{~JfIzsqhQiJZs1sldw(vFGc4#6~5Z/3'rbC>:/72zq}V;&tNn$|~(cE^b2]_S8)%,QUE<hqd*uu~$@J3&V_e/9XOxyI0]|J=l/~7)=cAbr8}7HBm+|'GvoZ~%)A57T;ouz+j_c#qx1m~0'N<A2E+@a#tMCKO`~C{S?89w,8b^aLSD"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List ":;UF#d_Eo_,(&P+K=p&~E^9k,fn>bMSG>%gVa=y~:ZIl`usHx{Vwf6g*7(q~+uy9dAG^z58I&#G$|A2~%<rUG5brNpyOU_I`C`L~G4m`E^<fv(8.dkym*e~'4+D&`Zk;[c^5d@zEg~Ag.E:^,UtHC|xQ'_?~$Qj[*tq1={Zdpr'n8~&qcvD1PtXm4[,'3/~'$u=&/M4W7Qy%u=~(fRIg89?v&R:L~&b||>D^eT3#"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
