import Uniform2754ChainWarmProofTraceStream16Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "5Z|NOdpgtOBl#G]3,Y9I&C<~%.RBQ7>*Ej&3Tk?g{s`ZUQE~(I0[z{m&mG)D<k@`8Fu[J,~%A0xi`4e/jXYwzG?9MCM<~M0[Aaun?=#d}UzfK9UN~'gnnhtZ|*(sw5kJ$dx~C/($eb2z/j0$$IRk~$Q_8KL%5^{17Le}~&N{5B6%XsPeDI~~~"
private def l4 : List Nat := eval% b90List "$)'&7'uT+N1|9+~$)II5w6CgYY.CL~xh>8t)<|x(V3n~fY%_zH^D=)iyp~Z^lGdW0RMk=*g~=1GZYzdffS'L?~2QT@,dVt/luuJ~%]@FTZ=/lv7G`~@RlwCvy0X]^~WT*H.uuIV~~"
private def z5 : List Nat := eval% b90List "=(JR9Oi4ng&SrMD~($G9YX3`oRj9g/C~97.aO@feh;c`]*~$HI)m%X@X:x8j/~bY&ZwLJYDoG^I~>'AGJ3X%<yPHD~2Y#$kxWi._Ge7~%]l8?Vr3JBLuR~BB|+jND>L&v~'X{M[lL/af~&b1Jv:w8J~&Uuppv5"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
