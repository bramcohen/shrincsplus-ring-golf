import Uniform2754ChainWarmProofTraceStream64Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ",J7Q23q|lP|A'i,0`>sDy~$2QJ6a@udj{VLb`AGi<Vt~&%}|`>p#BDHpyO&o[JtT~$I`l^eS=YmxfkJ58W7M~?}c9AXfC>X`sxz%J[~&_eos8deqvd@mF'O~=&aOWP2.2:D0AS~~~~~~"
private def l5 : List Nat := eval% b90List "v_M7@BRj;fUrZy~k^m7]X(ViZR$2a~j(Elc^9iF40_Bf~Z2(r=avgaIKQ#;~>+1=5pcM(&d6*L~&@]Ni{^k'URuP^~%1A{6PfYJvPg,~/,aU5x1UaR}~KWFKbYT%8~$(=$biD5~~~"
def wild6 : List Nat := eval% b90List "$2t=uCbSAEaYH[J~x48X@>FBE#l'p2~kTf?d#&G0T9UYv~Z9LsVK&)w+drl[~>+E]g&}39HWt{g~&@]p#15E(he1S$~%1BJeX8SD8$[@~//#m6@l(NPA~P;E<jVP[A~/DMKJk5b~,RPp^G|~65e)*~3UO"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
