import Uniform2754ChainWarmProofTraceStream16Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "IkPrBG5:WKJN:{G[|:&bn<fU;+~'>aNxAo[?bgD/@VvjIkH{@Rbn0~.g%FxuU2?_{L/CY6G>=dhpQVU~'a0x{bP|(LV+8Z;<zSC^D0y2~yI5/YlLX'J6mdQBQtmIkq#~,}v8?P)WY0jBA<dNQAijB~hE@H7Nd3;gPY_I1o1h}~&Ed?p9?3ni[(H?|R$o~,}Hw`GC3;u?SG)sw~6^8IDIsFAbu}ra~~"
private def l2 : List Nat := eval% b90List "~~~~~%9V[n7n6B2sdL~5hYE83c$LS}U$~3cw=%`xIHN;LJ~)hQz,3MbxV`?U~$njy454Ct%9ka~~"
private def z3 : List Nat := eval% b90List "&#%8Sv4E:$gR6k7)[<~$@V:J&KbY13z@]gw+3~.aw^:*.@;[Rj$1%:X~$#Vq,9|pzfp$F%@>,~1cGi`RkyN`+C]>=e~$kvc@fLPAa+kSOeJ~2wvL9]WHp?mjBrE~zw:Hv>rg9Dzp;^~&e9[pRs;P.LU.)~,qa|/@2@*Y|J9~*E(gUaTsE#U}~*.l;9ue#Nx"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
