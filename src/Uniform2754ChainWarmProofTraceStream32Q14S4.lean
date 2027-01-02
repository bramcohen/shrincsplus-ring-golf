import Uniform2754ChainWarmProofTraceStream32Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List ",LW2Oux6i^cpGL|ClTbdU'n~$8V/E;5I@zPl]J9Hney@+mQ~&B]00dbw/'oG5GFA^kksjz~$n[mou#]C53r6,SxFHKvf~O.`=s0<7',_ju7|+X;[~)yhaa3yz8qSu;z53R0~h#|Q8+eeFu#b]_NS~(.cw)O]&qVTyBb6~4cO_4{Eqo8hd5~~~~~~"
private def l4 : List Nat := eval% b90List ")jaa;+x./y7B)J~+/GSrSg2=I:W4|~)M@[.%_g)FUP**~&Ti/BkW9uwy7<G~&fQ'H=$E=w;cUA~%3rEI=TV?E;3s9~z5{p'2Wf<Z]fd~3U6+jJZ,%Gs:1~%20=&pO07bwj~*Vnzw&K$xu~~~~~"
private def z5 : List Nat := eval% b90List ")r'mh)YssD@$FM1|~$Lex2&>Cpr5bFPOS~)<W%'ZB09osDqpO~:L?{h9Il[g8.RK~(p6s&,}XVLC<?W~%L'}_z?}bej0}Q~|M*vR37Z$Rw,L~3c6P^q+H3k.#a~%dQh.F,DI>oj~$@+py[Jliha~$1T/,dfc9O~'A89%7`^~.w.S^;~4[zd~/W"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
