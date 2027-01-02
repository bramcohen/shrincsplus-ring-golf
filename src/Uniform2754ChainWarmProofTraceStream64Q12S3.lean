import Uniform2754ChainWarmProofTraceStream64Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "69DaApL&1NiWWI'Y8I(&ymbn~%7Aq%8dNAgA/y|cJV:|_|{DP~(g3k]b_dqGY:ha95[s6QBFC~%c.goVp6nc7cEu.[.f+n|n~Y7E3t*{,wv1T@P3ZGjYr~)|z$IZWQ$*i_L8<=2L6~Y8}MClKxuYIdc&Y$$~&+w59E;R^K69Ih}G~+Xevn^'Z#M?bhG~~~~"
def low3 : List Nat := eval% b90List "$Au+R;AL;,)O[Pl~$;ux:L_M%yJ{X#o~$%UsUvJvPTs3F_Q~vd.oYVHQ&D,{<s~V$&HR4cf6NN%fS~M|hU'}GC(1M$iC~9tP&9f:TW]X1lj~$O#B8%Q<fwCE'/~mA]AcHdQucBo~$wN2(F>mR`g~~~"
def wild4 : List Nat := eval% b90List "YXwy@mWzvz/4Vrh6~0a_+qZ+;L:X3G:u#~bR9RGledWv$R01y~&k6uC7/N'jAgDFL~xI]=vv=P*N&|jv~RAgqgL6PyGJ4%`~:>]RJHu:jKT+(c~$QB+>zXM**=oE:~v3tvGX(#&D=?~9MN(NM3gsL|~6(0%PC.{o|~FQE/p8tU~AP7cmo"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
