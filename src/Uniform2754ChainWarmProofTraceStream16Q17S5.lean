import Uniform2754ChainWarmProofTraceStream16Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "+`79`Z:h^g+_o>8^<K4wXm~$70^oCs0p/Fl+,Fircu_bu~&OuY7mIPdE5bkIhrbCbBh~%?`zLEhABG6'<0ilrnhD~i<R/%R5Fe?d[1>M_[G~22'rpZe}c4{ujr$v)~%%OT'1v'AUCq')pY~5]UXk=EMKy_dSj~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "5ZY`>Rr04N]eIW~5O4?yBt64b}>7Z~/.A],|CHw[=w]4~/rG+Cc&y%lO$Iz~)0qxYTKPI5?ZG)~'#{ciQ&{rk1Gck~$Q?qyW?}k>zEf%~$hoUt>iEPr*g5~0C:I[un@.@*~d@CmQ7e.b~~~~~~~~"
def wild6 : List Nat := eval% b90List "$aE|CkV%3P@BtXxd~CG[e@V?q84)b:Nm~$Vj<@B/o)w(qlw;~3=IYvdFoUOx`l*~)JZHZ@Nv{pQ4$O~''5Q?C]P`Zyo}j~$QZ[ke{UG_W$U5~$jVfaYrk(&_+l~6y&&zZpQM+m~3I>_vT/3Bu~2%51oR'Ux~$$I;'VMV~(&/9Rs~6ovw~WV~&~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
