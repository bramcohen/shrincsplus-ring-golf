import Uniform2754ChainWarmProofTraceStream16Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List ")pi_r&}+uU,td9`pIPow*b~zNe+/?;6.*ja_(Rj/F%(E~%kJI/=atv{i4^Awj>Em:d~$r5;<16tl,7`7RRb|8}J~[Li&w6-?`/>#Uy.<MH~.oZbIvLFxH$'d^RJn~$dBlUw.E)]X[^Rjl~29Yt&}N?FfF@>q~~~~~~~~~~"
def low5 : List Nat := eval% b90List "27u)}o]yet*ihQ~2-v;?PM'FtRT+A~,Z4;09G`|PTqQ,~-:oL7q8pZB6_fQ~(?8{lebAX<uCpu~&M3?.MRM=9PQ$Z~$>LC;%bxo:vb^W~$Sbu>'7KFuk6b~.'*t_sx@08e~]uFPL1:pP~~~~~~~~"
def wild6 : List Nat := eval% b90List "$HgT9X,q?Z2:8sb|~=pl7mWcr]5eI0H*~$As;XR)5@8VrD8f~06dU>#No,&?/eO~(UhIjU#E3u.Zj@~&O}y3B_9X'+iOp~$>e%>t`MvfoxyD~$U7jAkH$8MqMY~3xe|v;|oi(-~0xz0-?7,,o~/n<uu'b5v~xU$;jRL~'hSQUK~56q]~U}~&~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
