import Uniform2754ChainWarmProofTraceStream32Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List ",LW2Oux6i^cpGL|ClTbdU'n~$8V/E;5I@zPl]J9Hney@+mQ~&B]00dbw/'oG5GFA^kksjz~$n[mou#]C53r6,SxFHKvf~O.`=s0<7',_ju7|+X;[~)yhaa3yz8qSu;z53R0~h#|Q8+eeFu#b]_NS~(.cw)O]&qVTyBb6~4cO_4{Eqo8hd5~~~~~~"
def low4 : List Nat := eval% b90List ")jaa;+x./y7B)J~+/GSrSg2=I:W4|~)M@[.%_g)FUP**~&Ti/BkW9uwy7<G~&fQ'H=$E=w;cUA~%3rEI=TV?E;3s9~z5{p'2Wf<Z]fd~3U6+jJZ,%Gs:1~%20=&pO07bwj~*Vnzw&K$xu~~~~~"
def wild5 : List Nat := eval% b90List ")r'mh)YssD@$FM1|~$Lex2&>Cpr5bFPOS~)<W%'ZB09osDqpO~:L?{h9Il[g8.RK~(p6s&,}XVLC<?W~%L'}_z?}bej0}Q~|M*vR37Z$Rw,L~3c6P^q+H3k.#a~%dQh.F,DI>oj~$@+py[Jliha~$1T/,dfc9O~'A89%7`^~.w.S^;~4[zd~/W"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
