import Uniform2754ChainWarmProofTraceStream64Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "69DaApL&1NiWWI'Y8I(&ymbn~%7Aq%8dNAgA/y|cJV:|_|{DP~(g3k]b_dqGY:ha95[s6QBFC~%c.goVp6nc7cEu.[.f+n|n~Y7E3t*{,wv1T@P3ZGjYr~)|z$IZWQ$*i_L8<=2L6~Y8}MClKxuYIdc&Y$$~&+w59E;R^K69Ih}G~+Xevn^'Z#M?bhG~~~~"
private def l3 : List Nat := eval% b90List "$Au+R;AL;,)O[Pl~$;ux:L_M%yJ{X#o~$%UsUvJvPTs3F_Q~vd.oYVHQ&D,{<s~V$&HR4cf6NN%fS~M|hU'}GC(1M$iC~9tP&9f:TW]X1lj~$O#B8%Q<fwCE'/~mA]AcHdQucBo~$wN2(F>mR`g~~~"
private def z4 : List Nat := eval% b90List "YXwy@mWzvz/4Vrh6~0a_+qZ+;L:X3G:u#~bR9RGledWv$R01y~&k6uC7/N'jAgDFL~xI]=vv=P*N&|jv~RAgqgL6PyGJ4%`~:>]RJHu:jKT+(c~$QB+>zXM**=oE:~v3tvGX(#&D=?~9MN(NM3gsL|~6(0%PC.{o|~FQE/p8tU~AP7cmo"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
