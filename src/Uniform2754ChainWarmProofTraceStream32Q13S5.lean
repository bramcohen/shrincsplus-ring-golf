import Uniform2754ChainWarmProofTraceStream32Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "W8{`u%J`X(<@q)*J?zzuZ~)P[Iwfzw_(uhqn=y}0r;P~5@cFSOp*75Zq<,@vg|z>~+n,0lI);>o`9e5_^=uz~%1Et_5V/AJn=q^=4Tk~@%C@a/1hyL'vkhep~%dJa)dwL9n[f<l)~.MeY}IV3SgRN#~~~~~~"
private def l5 : List Nat := eval% b90List "'(}%^A1K$]rGur~&H'k02={1d{cF;~%nB*Vg7RU8$4yp~%PPrE=a[2AHDel~$F2&1p)H&.q+am~[RzpulH]GSXG%~+6ZL9u_]UJO|*~$?zMh/#bP8*t~(YCRiYfFdp~4RQmE;Bp~~~~"
def wild6 : List Nat := eval% b90List "D{[]V`{Dz>S/lW~,BxFGo*F_kbS|E~&/zNc6lHhkfxPd~%QO/QN0gT+>?Mx~$F7dOYwe_%gKNS~[SQ4j3H]'BaSB~+6_`7ep%kwtV/~$@8J0+}+oH%(~)[,gG6tDMM~%KGL|/|1S~%+qtXC{c~(zq,Q[~.,vQ~*i"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
