import Uniform2754ChainWarmProofTraceStream64Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "&}=+&U:aRcvUcP1_BT;Ga0%~TPRw2IO65lOb5I5g:^Y|?S~$S_#2`#pk9$8%d]l/*sw,n~yq4MZ^((FmN9$LE2q5q'~>3C4fZJh]UPJARt]9&s~(#Bm#OUduE.+ENauWT~_C}j5]uKHr*Ns8*E~(.vfsbu9N`(I}ez~~~~~~~~~"
def low4 : List Nat := eval% b90List "(/ef4r30aN1$0(;~'Q+y02_l&7JDozs~&8p<`OId2Mg)]UK~&Df't2Nf9BL|y9V~$x)4fl#n88/3bc@~$*uAn^&pN]'b@bJ~Ic9xHZzEI}gE^|~QDOSle#aY?'[/~&7a?90|qQmT<~2j|R{(u;Dm~~~~~~~"
def wild5 : List Nat := eval% b90List "6[N,@x0a`,6G8%Rj~')mUNybrSPOB&>K&~8dB+giRPNoQkC7v~&yb};I26r,+RcLm~$}MHs;sWD}<2+to~$+XKq/j<4fTrA^y~IhyOOgB3f#<%wY~QfA6d.Z0`lO:{~'[V:C}=L^kx>~&=sV0o?+Pc=~%zXOQ88+tQ~4Lyu)okA~iBP]C)~%?Ypv~'hj~+~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
