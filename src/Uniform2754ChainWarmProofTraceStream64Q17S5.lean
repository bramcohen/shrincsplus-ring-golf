import Uniform2754ChainWarmProofTraceStream64Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "DKDZ&/TZT<7716X#A2/=@~'aK0qaF_QQD(vUMU9BiV,~0Y*=Z}lQTb,3.4V8`af{~,*IfTv^7Db.8trFj//x~&&u_6'q8em}|jh7l)v~]?9i]FFg<8]DHK`)~*lxyMha=*af{H;|~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "'c>zJ7kyrEUz*fw~'p;c,vS`YU:P+By~(5C`av^?em>>%BI~%n0lG|Kcby$.A{M~$ZkqDL:E3o>bQjJ~W>Z49IOF4'7DiH~jb`'Tn6ief5[w~*M9'-+-$UTrk~XN{,G$jj5m~&-2DB;vxR~~~~~~~~"
def wild6 : List Nat := eval% b90List "19RyItSS8{3pJ&#~*Cr(N`Uxhv:@hLu~(El)N(Hc{jOJqmh~%nv]j,ok;eoi4Y/~$Zo&|E6$yR='(CF~W>llOaY(KELZJI~jc}eOE:uu?%KM~*Tf%U[5.[s$@~v4fHK#wP)f~gpLY3CN0k~bHwMR&=X~'VOr++=~:2Bc.~|_7~%i~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
