import Uniform2754ChainWarmProofTraceStream64Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "%Fdqu4bo}4olc[d^WLI'I:bPQk~:|F:cFt*cL7942;o'8xQ9sw9r~[W6P`/t{zBd?+PB*4T{>UeJs~:mFKU9$X[+LM,Gh{[vvB,&%~'C;{V};AL4m{lOdB|9ckFd~O*w2_:k=,?hCKo(8JtE#~&(]tGvw>#7]I]X+zn,v~0oY]gv)?wPliU6;&.~GY_q){L^ijdaAqb~~~"
def low2 : List Nat := eval% b90List "4$_V0_</Y}%Ix+~9X#T2egY_2hPQR~8iLga*(]{=as>6~;g9^=3%G#J+]q_~c8^QQf,7]U+?Xd~PzNnR>98}(u'9V~;{xyRwM/aK&$9K~+Iyw0;G5e5N3M?~XwG),|6bPZcx%~),hE].2aY`&}~~"
def wild3 : List Nat := eval% b90List "?l6`T_(_{8(c`q#Q6~,Q@4?2f3B?kLXNBk$~f'=Y,v2MGgqTsCdA~(;XaxN#I]%tBQQe'~kNW:VpWwX`qqDg=~,^kSmgS=d.M1*Q)~$.}N]#iQ$}22hS*~1Amw5c:*>|k<2d~lQk&vQd<mdnQ{~S+x<KAOa=JM|~I]jupwJhWZR~H9hwyv9`r"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
