import Uniform2754ChainWarmProofTraceStream16Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "5Z|NOdpgtOBl#G]3,Y9I&C<~%.RBQ7>*Ej&3Tk?g{s`ZUQE~(I0[z{m&mG)D<k@`8Fu[J,~%A0xi`4e/jXYwzG?9MCM<~M0[Aaun?=#d}UzfK9UN~'gnnhtZ|*(sw5kJ$dx~C/($eb2z/j0$$IRk~$Q_8KL%5^{17Le}~&N{5B6%XsPeDI~~~"
def low4 : List Nat := eval% b90List "$)'&7'uT+N1|9+~$)II5w6CgYY.CL~xh>8t)<|x(V3n~fY%_zH^D=)iyp~Z^lGdW0RMk=*g~=1GZYzdffS'L?~2QT@,dVt/luuJ~%]@FTZ=/lv7G`~@RlwCvy0X]^~WT*H.uuIV~~"
def wild5 : List Nat := eval% b90List "=(JR9Oi4ng&SrMD~($G9YX3`oRj9g/C~97.aO@feh;c`]*~$HI)m%X@X:x8j/~bY&ZwLJYDoG^I~>'AGJ3X%<yPHD~2Y#$kxWi._Ge7~%]l8?Vr3JBLuR~BB|+jND>L&v~'X{M[lL/af~&b1Jv:w8J~&Uuppv5"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
