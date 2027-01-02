import Uniform2754ChainWarmProofTraceStream16Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "(5&QdY*KB/hyZ>}8H}MsWO~d.z9;:W+;:y()lVQ^u(C)~%&1d%HlA.H`_Yu<vg6V1k~$<bb@^r4pim],rteP|AN~G>l?X.sCyY&)A(M23s~*(`).^Ee,#5uH)B8y~xfY5Vo0Qu9QMg|=~*TDwWy@.n$u[Ky~~~~~~~~~"
def low5 : List Nat := eval% b90List "+CtI7xuZzHq,CM~)}-pq$G-@9mZCv~(GahV+G4F[L3&9~(E;h`@,zTPu'TT~&+-x7Mokp%f@Uu~$z%vRhyh,So%LB~YvLe0wh?SJ3$'~f}ePA=kc;8<b~'mV|S2wiJMs~9^,LVqudy~~~~~~~"
def wild6 : List Nat := eval% b90List "QfQJR{sK[O-x$2t~,]$%C:;)|ua/e@;~OUK}]2SxPkgBL@~)GTrK5nXX(g*N(~&3)}#u^R0{9E?P~${%a4cOaz+?yx4~Z#o'o&d?AE$.&~gSLk&oE,EIrX~)t}J(RB2'g6~'x]`%Qt;S4~'OLfjvu]m~<T?<E+'~$5P1n^~&cs|~*o~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
