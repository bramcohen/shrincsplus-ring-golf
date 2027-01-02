import Uniform2754ChainWarmProofTraceStream64Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ")^VHcOtvyBIs`5d)lON+1~kqbp`nU@^=sXlSpRM]_)~%%o<0PJYM2'A`0ck6NY5~rP<bu{5BrxI^7c_N]h~3CeDeO.0^JtU%9r1H~$i?VdICZx1G62A,?~*g,[+WHnx6`Q0p~~~~~"
private def l5 : List Nat := eval% b90List "wUTfKt]:SQcY}j~$%dfa#sw[nNVd7U~ce|R1V,PW4XYyM~C^jB,ns{%Lt7Ly~4)>8Cd<nc$CZ+7~%j^[k,`?i:6*^>~q>Amw(v`{Ilb~&cyF8V+3P)q~.Z#`k,m2h~7/r>s5`~~"
def wild6 : List Nat := eval% b90List "$,N.F9R(]o|u]aq~$/g{?2Hje8M,B>a~dg_uwt<N%mX)G*~CcanC&1R^V%C{f~4)KwIP%$8V&<gJ~%j^sKH^=;1cvX{~q>X(t|9%VYwW~&d6tWJ^3TLy~/?7s;Mw;^~$e;RGpwQ~$F$zuqW~$Ak?1"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
