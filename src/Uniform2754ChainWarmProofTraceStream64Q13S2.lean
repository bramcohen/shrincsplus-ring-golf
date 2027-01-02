import Uniform2754ChainWarmProofTraceStream64Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "&Wl[/^uD>Q=t=m$P]T4+VMB=dE~I#dgWrX,>Tls|n1hsN+zXz^{i~$(;u:Zfr^:53ht:3+(crOyM(O~R1voBf_;,W)COP8*`2@n'zn~.q[<b>Q);HMP.0U.m*]P.*~$T%%q^HbqCZ/oQwO9l[0Q~0tq]djtGIns(Gd7DlTh~p8u($I:=:fCSO5#I8~&Pe}+)]TT$n:6:#&~*fam#G|,.3s$]o~~~~"
private def l2 : List Nat := eval% b90List "$raU^#6NPyW@1JX~${M,|2+7Baxh9yN~$d//:V|;L9^1%#;~$0sg5,+kYB{lBL`~}Ubs[E0dDtSYO?~XnAY:=Bs>e1hM9~ROQ'Dfp=JRshQz~</5#J'_r0SO6l+~${ra4jD<^CQwdf~$'KsrV8wz+=L(~~~~"
private def z3 : List Nat := eval% b90List "*[)f;8,.js.ER/fxBa~%`7&=?XP**}x%DA][W~6j1QcR^/HbpPHs{]?~$UmfwVdKftt^{WQ0`~8bm6VMGp=MV%@|D]~%dl>z['%=W:)T=E'~;):0e&0`39t%2,h~$epAC9+wVeP^.8w~*Q'Oy*H_)M71Fv~1>@%a$r,][_Ab~/FoZ**R:.FcM~D=Kev*D{%a~ZZ*:S=Mi~Mig;O1"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
