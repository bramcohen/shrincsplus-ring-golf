import Uniform2754ChainWarmProofTraceStream16Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "(P-pndSY?_YB7J@(q3f2x{C^=~g+lZ+Gql^l*}LII@l2|>46;%~%-Cm%a6GE0#g&k5?um0+`Sx1~$?|]JD,dy`:jF`kq_bW1pdG~GgQ4yHiB$oQ__),5Em#6'~)|}'?-PB{HX8a{_)y51j~u@>8+})<t@%RO23_5)~*S&qX,f1r:cGirQwY~Q9;BwZW2'{L5$:g~%3HkI3QOHcC21u~~~~~~"
def low3 : List Nat := eval% b90List "(k%2^o/Ue98G}S~(]7ymB7@{kjV97~'S%ELp08us/;{g~&-CT?1)|@;=Y2y~&af286MGL<CWPH~%&|^Bvt?<;p)L;~$ph|$uiDsj.7[V~pmaUs*Sw>Zw=w~0B@a>m#TDPwV*~.o$9S-Wz'V+i~~~~~~"
def wild4 : List Nat := eval% b90List "&b[g+{&A,;v1JaN636~|kXoH/eN&`B?QR2DJ~(B<9*.#vPsr%.aS@&~=z1d(f}E<}j4w9>.~&ZbOKXllQjo=(iAV~MGVvvTuMsfw$D{D~&|?OKVHL_T;f]M3~:u4v/$2L(3?8@y~$.q6{QW@x3fO%9~%AY*lhceNL*Q^~%,:8WS,yU^vn~-'Yv0Z0}Y8~EJ]`'j4V~t.s>]v~$:Oy7~my"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
