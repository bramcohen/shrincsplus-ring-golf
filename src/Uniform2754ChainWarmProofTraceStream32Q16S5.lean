import Uniform2754ChainWarmProofTraceStream32Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$I)Pf9S&+uco,4vL@^3WOz~5:j0.I,i+w:{.#SDGC8PQ~TcVVy{}wj{^w>k1wMnwz~BF8{9YRWWkfnI5pE?M'~,I4P1V9%4znJ489}Ty~$m&*aZS67_.u_W0y>~947cTDz4.KCFn/]~$e+QDV1Nz$)Hj%~~~~~~~~~"
private def l5 : List Nat := eval% b90List "0B^1FAC5a&}_E$~3Ek'q&qP0nyI.:~1)OBoJc^&9LAmX~*A(Muyt|#o%$Dq~(DebFa41,'[Tbo~%E#KA)A9qBrGA=~Bn651S55kmiJt~49SrV>]%$euC~$1e|X#%vSr7~(>{Y)X:H)~~~~~~~"
def wild6 : List Nat := eval% b90List "0FXXlCR55S{euH6~%b<:L9jlU1kS&hs~;GNOU/XIU`p8(e~*YcW?j0+v[o9Bt~(Fg^=mO/R(ckk0~%E:H&Fz%tn'd)G~Bp9Nk9`?e?_PG~4E:jTTa]sGsi~$_=Py5Az,K/~$3QdULS}s4~$(%v&SYF`~(rdnyO|~<Fk1A~nG+~$e~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
