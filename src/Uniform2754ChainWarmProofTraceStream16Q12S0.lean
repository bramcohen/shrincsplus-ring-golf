import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,12,1,590516952251468455727555,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "6=2O)B.^%BWJ@K>KD6%S&z)h}r]$4~*Jr>6EL|T)|/<cT(b`;#)j,^a^I$Y~D,tg1y16D}p&XJaDt22Y6;H`yOC&~_1a(V`q[{WH]f*S{Wd98Xo$R';a~_}6w&F8|Qe,89sXOJ|5Z:]AP,{~JfIzsqhQiJZs1sldw(vFGc4#6~5Z/3'rbC>:/72zq}V;&tNn$|~(cE^b2]_S8)%,QUE<hqd*uu~$@J3&V_e/9XOxyI0]|J=l/~7)=cAbr8}7HBm+|'GvoZ~%)A57T;ouz+j_c#qx1m~0'N<A2E+@a#tMCKO`~C{S?89w,8b^aLSD"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List ":;UF#d_Eo_,(&P+K=p&~E^9k,fn>bMSG>%gVa=y~:ZIl`usHx{Vwf6g*7(q~+uy9dAG^z58I&#G$|A2~%<rUG5brNpyOU_I`C`L~G4m`E^<fv(8.dkym*e~'4+D&`Zk;[c^5d@zEg~Ag.E:^,UtHC|xQ'_?~$Qj[*tq1={Zdpr'n8~&qcvD1PtXm4[,'3/~'$u=&/M4W7Qy%u=~(fRIg89?v&R:L~&b||>D^eT3#"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
