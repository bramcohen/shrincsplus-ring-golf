import Uniform2754ChainWarmProofTraceStream64Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "M0>vP:}*-yl2J:;.<((<.>I?~(q.}Y[BC#m@niz_ktDKsrv4n~3z<`7<J`)T[`KdU?w20QM5p~.BvuTJ.^?YX;y}eNCi{i.R~&mgarO+H1S-WlSof?trSF~l;uW1.<M8:9@(l*f.w#~-PDjQjL:A4WZvuMj@C~$-A-<XYwe3&.)_u{O~*R.#'NM(w3}R,xE~~~~~~~~~"
def low3 : List Nat := eval% b90List "*$V5D^kCQ(l<||i~)fZJIc$-fhtu.IK~*Fae@U.'A2z2/an~'@Rl|a#6-ghaU+g~'^]Zw>D+I>vJ,cD~%;hkz4qi}vPTti;~$a'6b=9XON:SGud~WYgxzfTpOI>zE.~df[R5vXD1{H,w~&ghK'YIbpG[o~~~~~~~~"
def wild4 : List Nat := eval% b90List "$s:e4MO^9y+;C?b-}Q~NL2vNsA=@@*B2{<}<~%Racx]=e^wxxf$4pp~.V;<ECdvlpyJ[b{i~$QOJ&]o$4hyZISNv~6CS/zjfEcHWG&Rv~&;q^%EnHvlj0B,w~avjp$*'c;gNbI$~$-VuCja'<9EJ9'~xX.`Tko5j41W~qx}H`2Gj5m;~(cq0=Yp4}U~?x8P|Z7>~$7eB{'J~&Jela~)^&~,~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
